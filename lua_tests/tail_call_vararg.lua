-- A function JIT code called tail calls a vararg function. Its frame has no callstack entry to
-- record the callee's function slot in, so the tail call goes to the interpreter. See Note [Frame
-- ops].
local function va(...) return ... end
local function f(x) return va(x) end

local s = 0
for i = 1, 300 do s = s + f(i) end
print(s)
-- EXPECT: 45150
