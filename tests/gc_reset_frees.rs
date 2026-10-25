//! Proves `Heap::reset` (run at the end of `Vm::scope`) actually frees the objects allocated
//! during the scope, rather than leaking them. Each object counts its drop. A cell's finalizer
//! drops it and then frees its block, so every drop is a free. See Note [Cell heap].
//!
//! Only meaningful without `gc_sanitize`: that feature deliberately leaks objects (marking
//! them dead instead of freeing) so the sanitizer can catch use-after-free.
#![cfg(not(feature = "gc_sanitize"))]

use std::sync::atomic::{AtomicUsize, Ordering};

use lunacy::gc::{Gc, Heap};

static DROPS: AtomicUsize = AtomicUsize::new(0);

struct Counted;

impl Drop for Counted {
    fn drop(&mut self) {
        DROPS.fetch_add(1, Ordering::Relaxed);
    }
}

#[test]
fn reset_frees_scope_allocations() {
    Heap::init();
    const N: usize = 1000;
    for _ in 0..N {
        let _ = Gc::new(Counted);
    }
    assert_eq!(Heap::live_bytes() > 0, true, "allocations should be tracked live");

    let before = DROPS.load(Ordering::Relaxed);
    Heap::reset();
    let freed = DROPS.load(Ordering::Relaxed) - before;

    assert_eq!(freed, N, "reset freed {freed} objects, expected the scope's {N}");
    assert_eq!(Heap::live_bytes(), 0, "reset should zero tracked live bytes");
}
