-- A metamethod handler is called from an inlined callee whose frame isn't made yet. The handler's
-- tail call keeps it from being inlined, so the call is made, and makes the frames first. The code
-- after the call continues in the made frames.

local function sum(n, f)
  local s = 0
  for i = 1, n do s = s + f(i) end
  return s
end

local function id(x) return x end
local u = newproxy(true)
getmetatable(u).__sub = function(a, b) return id(b) end
print(sum(300, function(i) return u - i end))
-- EXPECT: 45150
