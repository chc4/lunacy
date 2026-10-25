-- A metamethod handler stores into its caller's table only on its second call, an effect its first
-- call's code lacks. The return the code after the call guards on carries the handler's effects,
-- so after the second call the caller reads the field's new value. The handler's tail call keeps it
-- from being inlined, so the call is made.
local function id(x) return x end
local t = {x = 1}
local u = newproxy(true)
getmetatable(u).__sub = function(a, b)
  if b == 2 then t.x = 5 end
  return id(b)
end

local function run(t, n)
  local total = 0
  for i = 1, n do total = total + (u - i) + t.x end
  return total
end
print(run(t, 300))
-- EXPECT: 46646
