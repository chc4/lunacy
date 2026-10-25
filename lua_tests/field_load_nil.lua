-- A table whose own field is nil finds the field through `__index`, read by a load rebuilt
-- without its hash key. `run` inlines each call, so the copies of the load get both layouts. Run
-- interpreted, then JIT compiled. See Note [Single-use hash keys].
local function own_field(o)
  return o.x
end
local mt = {__index = {x = "inherited"}}
local cleared = setmetatable({x = 1}, mt)
cleared.x = nil
local function run()
  local plain, own = setmetatable({}, mt), setmetatable({x = "own"}, mt)
  print(own_field(plain), own_field(own), own_field(cleared), own_field(plain), own_field(own))
end
run()
own_field.__jit = 1
run()
-- EXPECT: inherited	own	inherited	inherited	own
-- EXPECT: inherited	own	inherited	inherited	own
