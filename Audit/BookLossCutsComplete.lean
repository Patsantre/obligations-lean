import Audit.BookLossCutsShared
namespace Obligations.Audit.BookLossCuts
open Damages Damages.Cover
open CoverDamageExamples (endWork)
open Surety (Moment)
open Penalty (DamagesRule)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option quotPrecheck false
open PersonalLiquidationConsistency (Sequence)
variable (part objected intact yes : Bool) (seq : Sequence)
variable (s other : Nat) (r : DamagesRule) (x y a b : Nat)

local notation "At" => shared part objected intact yes seq

theorem examples105 :
    At 1400 600 .offset 0 0 2000 600 ∧
    At 1400 600 .offset 2100 0 0 500 ∧ At 1400 600 .offset 2000 100 0 500 ∧
    ¬ At 1401 600 .offset 0 0 2000 600 ∧ ¬ At 1400 601 .offset 0 0 2000 600 ∧
    ¬ At 1400 600 .cumulative 0 0 2000 600 := by
  simp only [← decision105]
  decide

theorem inverse105 (h : At s other r x y a b) :
    a + b = 2600-(x+y) ∧ (0 < a → 0 < b → a+x = 2000 ∧ b+y = 600) := by
  have t := h.2.2.2.2.2
  have eq := (selected r).mp t.1
  have result := t.2.2
  rw [eq] at result
  have l := balance x y
  rw [result] at l
  exact ⟨l,fun m n => (positive x y a b m n).mp result⟩

theorem boundary105 (r' : DamagesRule) :
    (accept s other r x y a b = true ↔ At s other r x y a b) ∧
    (At s other r x y a b → a + b = 2600-(x+y)) ∧
    (outstanding r = outstanding r' ↔
      ∀ u v, BookRemedy.result (model r) u v = BookRemedy.result (model r') u v) ∧
    (ledger r).award none (day 20) (day 30) Prod.mk = .ok {} ∧
    (Head.mk actual.id (day 22) (proved 23) (.actual (.judicial none))).value market (day 22) (day 23)
      = .error (.estimateRequired actual.id) ∧
    live 23 = .ok true ∧ live 26 = .ok false ∧
    Cover.award (ledger r) breach actual.id endWork batch (quotes s) (.deals true)
      (day 26) (day 30) Prod.mk = .error .scope ∧
    BookRemedy.result (model .offset) 2100 0 = (0,500) ∧
    BookRemedy.result (model .offset) 2000 100 = (0,500) := by
  exact ⟨decision105 ..,fun h => (inverse105 part objected intact yes seq s other r x y a b h).1,
    (initial ..).trans (identify ..).symm,noFailure r,missing,threatWindow.2.1,threatWindow.2.2.1,
    repeatHead s r,ambiguity⟩

end Obligations.Audit.BookLossCuts
