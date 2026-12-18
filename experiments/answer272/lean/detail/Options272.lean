import Blocks
namespace Ledger.Detail
set_option autoImplicit false
set_option maxHeartbeats 30000000
set_option maxRecDepth 16000

/-- Шесть общих координат неизменны. Индекс первого частного факта равен нулю. -/
def replacement (n i a : Nat) : Nat × Row :=
  if n == 4 && i == 0 && a == 3 then (0,[1,2]) else
  if n == 19 && i == 2 && a == 2 then (0,[1]) else
  if n == 24 && i == 1 && a == 2 then (0,[1]) else
  if n == 45 && i == 0 && a == 0 then (1,[2]) else
  if n == 50 && i == 0 && a == 4 then (1,[2,3]) else
  if n == 50 && i == 1 && a == 2 then (0,[1]) else
  if n == 51 && i == 0 && a == 2 then (0,[1]) else
  if n == 59 && i == 0 && a == 2 then (0,[1]) else
  if n == 124 && i == 2 && a == 2 then (0,[1]) else
  if n == 134 && i == 2 && a == 2 then (0,[1]) else
  if n == 138 && i == 0 && a == 2 then (0,[1]) else
  if n == 141 && i == 0 && a == 2 then (0,[1]) else
  if n == 143 && i == 0 && a == 2 then (0,[1]) else
  if n == 143 && i == 2 && a == 2 then (0,[1]) else
  if n == 146 && i == 1 && a == 3 then (0,[1,2]) else
  if n == 147 && i == 2 && a == 9 then (0,[1]) else
  if n == 155 && i == 0 && a == 2 then (0,[1]) else
  if n == 156 && i == 1 && a == 2 then (0,[1]) else
  if n == 170 && i == 1 && a == 2 then (0,[1]) else
  if n == 170 && i == 2 && a == 2 then (0,[1]) else
  if n == 178 && i == 0 && a == 3 then (0,[1,2]) else
  if n == 185 && i == 4 && a == 2 then (0,[1]) else
  if n == 219 && i == 1 && a == 2 then (0,[1]) else
  if n == 222 && i == 2 && a == 2 then (0,[1]) else
  if n == 224 && i == 2 && a == 0 then (1,[2]) else
  if n == 232 && i == 0 && a == 2 then (0,[1]) else
  if n == 232 && i == 1 && a == 2 then (0,[1]) else
  if n == 236 && i == 0 && a == 2 then (0,[1]) else
  if n == 236 && i == 1 && a == 2 then (0,[1]) else
  if n == 236 && i == 2 && a == 2 then (0,[1]) else
  if n == 237 && i == 1 && a == 2 then (0,[1]) else
  if n == 237 && i == 2 && a == 2 then (0,[1]) else
  if n == 246 && i == 3 && a == 2 then (0,[1]) else
  if n == 248 && i == 1 && a == 3 then (0,[1,2]) else
  if n == 258 && i == 0 && a == 2 then (0,[1]) else
  if n == 258 && i == 1 && a == 2 then (0,[1]) else
  if n == 263 && i == 0 && a == 2 then (0,[1]) else
  if n == 265 && i == 0 && a == 2 then (0,[1]) else
  if n == 265 && i == 1 && a == 2 then (0,[1]) else
  if n == 265 && i == 2 && a == 2 then (0,[1]) else
  if n == 269 && i == 1 && a == 2 then (0,[1]) else
  if n == 270 && i == 0 && a == 2 then (0,[1]) else
  if n == 270 && i == 1 && a == 2 then (0,[1]) else
  if n == 272 && i == 1 && a == 2 then (0,[1]) else
  (a,[])

def vary (n : Nat) : Alternatives := fun i a =>
  let x := replacement n i a
  x.1 :: x.2

theorem proper (n : Nat) : Proper (vary n) := by
  intro i x
  simp [vary]

end Ledger.Detail
