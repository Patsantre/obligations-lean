import Audit.BookLossCutsFile
namespace Obligations.Audit.BookLossCuts
open Damages Damages.Cover
open CoverDamageExamples (endWork)
open Surety (Moment)
open Penalty (DamagesRule)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option quotPrecheck false

def model (r : DamagesRule) : BookRemedy.Model := ⟨r,2000,2600⟩

def label : DamagesRule → Nat
  | .offset => 0
  | .exclusive | .choosePenalty => 1
  | .cumulative => 2
  | .chooseLoss => 3

theorem identify (a b : DamagesRule) :
    (∀ x y, BookRemedy.result (model a) x y = BookRemedy.result (model b) x y) ↔
      label a = label b := by
  rw [← BookRemedy.exact]
  unfold BookRemedy.agrees
  cases a <;> cases b <;> decide

theorem initial (a b : DamagesRule) :
    outstanding a = outstanding b ↔ label a = label b := by
  rw [splitAward,splitAward,Except.ok.injEq]
  cases a <;> cases b <;> decide

theorem balance (x y : Nat) :
    let r := BookRemedy.result (model .offset) x y
    r.1 + r.2 = 2600-(x+y) := by
  rw [BookRemedy.formula]
  simp [model,BookRemedy.balances,BookRemedy.base]
  omega

theorem positive (x y a b : Nat) (p : 0 < a) (q : 0 < b) :
    BookRemedy.result (model .offset) x y = (a,b) ↔
      a+x = 2000 ∧ b+y = 600 := by
  rw [BookRemedy.formula]
  simp [model,BookRemedy.balances,BookRemedy.base]
  omega

theorem ambiguity :
    BookRemedy.result (model .offset) 2100 0 = (0,500) ∧
    BookRemedy.result (model .offset) 2000 100 = (0,500) := by
  constructor <;> rfl

end Obligations.Audit.BookLossCuts
