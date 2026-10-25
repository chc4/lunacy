{
  description = "lunacy — Lua 5.1 JIT; devshell for `just run <benchmark>`";

  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/nixos-unstable";
    flake-utils.url = "github:numtide/flake-utils";
    fenix = {
      url = "github:nix-community/fenix";
      inputs.nixpkgs.follows = "nixpkgs";
    };
  };

  outputs = { self, nixpkgs, flake-utils, fenix }:
    flake-utils.lib.eachDefaultSystem (system:
      let
        pkgs = import nixpkgs { inherit system; };

        # Cargo.toml pins `cargo-features = ["panic-immediate-abort",
        # "profile-rustflags"]` and `edition = "2024"`, all of which require a
        # nightly toolchain. rust-src is included so the `unsafe`/`sonic`
        # profiles that build-std also work out of the box.
        rustToolchain = fenix.packages.${system}.complete.withComponents [
          "cargo"
          "rustc"
          "rust-src"
          "clippy"
          "rustfmt"
          "rust-std"
        ];

        # The Justfile invokes `lua5.1` / `luac5.1` and `lua5.5` / `luac5.5`,
        # but nixpkgs' lua5_1 and lua5_5 ship unversioned `lua` / `luac`.
        # Provide the versioned aliases; lua5_5 is only reachable through them.
        # Perfetto's trace processor, which reads traces as Perfetto's UI does:
        # the prebuilt the `perfetto` Python module would download on first use
        # (its manifest's URL and hash), and the module, pointed at it. `just
        # trace*` summarizes the `tracing` feature's traces with them.
        traceProcessor = pkgs.stdenv.mkDerivation {
          pname = "trace_processor_shell";
          version = "57.2";
          src = pkgs.fetchurl {
            url = "https://commondatastorage.googleapis.com/perfetto-luci-artifacts/v57.2/linux-amd64/trace_processor_shell";
            sha256 = "55ba613fc6d4f71df81eee2dbfc293020063655c241b3e314bff75345b802684";
          };
          dontUnpack = true;
          nativeBuildInputs = [ pkgs.autoPatchelfHook ];
          buildInputs = [ pkgs.stdenv.cc.cc.lib ];
          installPhase = "install -Dm755 $src $out/bin/trace_processor_shell";
        };
        perfettoPython = pkgs.python3Packages.buildPythonPackage rec {
          pname = "perfetto";
          version = "0.58.2";
          format = "wheel";
          src = pkgs.python3Packages.fetchPypi {
            inherit pname version format;
            dist = "py3";
            python = "py3";
            sha256 = "024d37db3e1938a0247311337daf419c7204af757fb303cdc1dca46fa8d83cfe";
          };
          propagatedBuildInputs = [ pkgs.python3Packages.protobuf ];
        };

        # tcvm, a Lua VM in Rust, which `just hyperfine-full` compares against: its
        # `ljr-prototype-2` branch at a pinned commit, built with the nightly it pins
        # (its rust-toolchain.toml), whose features ours has moved past. Its CLI is
        # `tcvm` here.
        tcvmToolchain = (fenix.packages.${system}.toolchainOf {
          channel = "nightly";
          date = "2026-04-05";
          sha256 = "sha256-0Voayvkfg3iryLFFLeM2K3rG5OOl58lSoKSpn7bAZYY=";
        }).withComponents [ "cargo" "rustc" "rust-std" ];
        tcvm = (pkgs.makeRustPlatform { cargo = tcvmToolchain; rustc = tcvmToolchain; }).buildRustPackage rec {
          pname = "tcvm";
          version = "ljr-prototype-2-8428fbb";
          src = pkgs.fetchFromGitHub {
            owner = "xacrimon";
            repo = "tcvm";
            rev = "8428fbbc677834234871f6eba2a01970ec56c8a5";
            sha256 = "sha256-Ve2+iDDDAL3M+Bs9oiRWcaLOv0FAPf8lmNLh02rRMCE=";
          };
          cargoLock.lockFile = "${src}/Cargo.lock";
          cargoBuildFlags = [ "-p" "tcvm-cli" ];
          doCheck = false;
          postInstall = "mv $out/bin/tcvm-cli $out/bin/tcvm";
        };

        luaVersioned = pkgs.runCommand "lua5.1-versioned" { } ''
          mkdir -p $out/bin
          ln -s ${pkgs.lua5_1}/bin/lua  $out/bin/lua5.1
          ln -s ${pkgs.lua5_1}/bin/luac $out/bin/luac5.1
          ln -s ${pkgs.lua5_5}/bin/lua  $out/bin/lua5.5
          ln -s ${pkgs.lua5_5}/bin/luac $out/bin/luac5.5
        '';
        packages = [
            rustToolchain
            pkgs.just         # `just` task runner
            pkgs.lua5_1       # Lua 5.1 (unversioned `lua`/`luac`)
            luaVersioned      # `lua5.1` / `luac5.1`, `lua5.5` / `luac5.5` for the Justfile
            pkgs.hyperfine    # used by the `just hyperfine*` recipes
            pkgs.luajit       # the reference JIT `just hyperfine` compares against
            pkgs.luau         # Luau, which `just hyperfine-full` compares against
            tcvm              # tcvm, which `just hyperfine-full` compares against
            pkgs.graphviz     # `dot`, which the `graph` feature renders block graphs with
            # tools/*.py, and `perfetto` for traces (`just trace*`)
            (pkgs.python3.withPackages (ps: [ perfettoPython ps.pillow ]))
            traceProcessor    # Perfetto's trace processor, for the `perfetto` module
            pkgs.perf         # `just flamegraph`
            pkgs.cargo-flamegraph
            pkgs.gdb          # backtraces of crashes in JIT code and stencils
            pkgs.strace       # a run's system calls, where perf can't trace them
            pkgs.jq           # cargo's JSON output, for the binaries it builds
            pkgs.uxn          # `uxnasm`, which assembles varvara/roms, and `uxncli`
            pkgs.SDL2         # the `varvara` bin's window, input and GL context
            pkgs.xvfb-run     # `just varvara-screenshot`: a virtual X display
            pkgs.imagemagick  # `just varvara-screenshot`: `import`, which captures it
          ];

        # mimalloc (and other -sys crates) need a C toolchain to build.
        nativeBuildInputs = [
          pkgs.stdenv.cc
          pkgs.pkg-config
        ];

        shell = pkgs.mkShell {
          inherit packages nativeBuildInputs;

          RUST_SRC_PATH = "${rustToolchain}/lib/rustlib/src/rust/library";

          # The `varvara` bin's libraries at run time (`just varvara*`): SDL, and
          # GL through libglvnd to Mesa, which renders in software on a virtual
          # display.
          VARVARA_LIBRARY_PATH = pkgs.lib.makeLibraryPath [ pkgs.SDL2 pkgs.libglvnd pkgs.mesa ];
          VARVARA_MESA = "${pkgs.mesa}";
        };

        # Everything the shell's environment refers to, and the flake's inputs, which entering
        # it roots against `nix-store --gc`: the checkout's `.nix-gcroot`, the shell it entered
        # last. A root whose checkout is gone holds nothing.
        shellRoot = pkgs.writeText "lunacy-devshell-root"
          (pkgs.lib.concatMapStringsSep "\n" toString [ shell.inputDerivation nixpkgs flake-utils fenix ]);
      in
      {
        devShells.default = shell.overrideAttrs (_: {
          shellHook = ''
            nix-store --add-root "$(git rev-parse --show-toplevel 2>/dev/null || pwd)/.nix-gcroot" --indirect --realise ${shellRoot} > /dev/null
            echo "lunacy devshell — try: just run nbody"
          '';
        });
      });
}
