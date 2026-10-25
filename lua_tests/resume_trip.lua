-- A metamethod handler trips the watchpoint of a frozen table its caller's code knows, while the
-- call is paused. The code after the call reads the table's new value. The handler's tail call
-- keeps it from being inlined, so the call is made and its return guarded on.
local frozen = jit and jit.frozen or function(t) return t end

local function id(x) return x end
local s = {1}
local u = newproxy(true)
getmetatable(u).__sub = function(a, b)
  if b == 150 then s[1] = 10 end
  return id(b)
end

local function run(t, n)
  t = frozen(t)
  local total = 0
  for i = 1, n do total = total + (u - i) + t[1] end
  return total
end
print(run(s, 300))
-- EXPECT: 46809
