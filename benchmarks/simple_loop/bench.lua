-- A loop summing its index: the simplest loop the JIT compiles, to read its blocks by.
function run_iter(N)
  local s = 0
  for i = 1, N do
    s = s + i
  end
  return s
end
