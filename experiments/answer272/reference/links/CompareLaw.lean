import Conclusions
import Omissions
import Timing
import BranchSupport

/-! Мост используется ПОСЛЕ проверки двух программ. Этот модуль
отсутствует в путях импорта исполняемой проверки. -/
namespace After
open Ledger
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 32768

def Agrees (g : Gate) (old : Whole.Rule) : Prop :=
  (∀ s, accepts g s = true ↔ Whole.valid old s = true) ∧
  (∀ s n, answer g s = some (readOne n) ↔
    Whole.answer (.ok old) s = some n)

def Reads (g : Gate) (r : Row) : View :=
  match g with
  | .ready _ q _ => q r
  | .stop .. => .unknown

def Has (a : Whole.Rule) (r : Row) := ∃ b ∈ a.branches, a.fits b r = true

theorem law (g : Gate) (h : admissible g = true) (a : Whole.Rule) (reg : Whole.Regular a)
    (link : ∀ r, Branch.Entries g r ↔ Has a r)
    (project : ∀ r, Has a r → ∀ v, Reads g r = readOne v ↔ a.see r = some v) :
    Agrees g a := by
  have pass : ∀ s, accepts g s = true ↔ Whole.valid a s = true := by
    intro s
    rw [Branch.interpretation _ h,reg.criterion]
    simp only [Whole.Exact,link,Has]
  refine ⟨pass,?_⟩
  intro s n
  cases g with
  | stop => contradiction
  | ready m q b =>
    specialize pass s
    change valid m s = true ↔ Whole.valid a s = true at pass
    cases v : valid m s with
    | false =>
      have no : Whole.valid a s = false := by simpa [v] using pass.symm
      simp [answer,Whole.answer,v,no]
    | true =>
      have yes := pass.mp v
      have live := Ledger.nonempty v
      simp only [answer,Whole.answer,v,yes,if_true,Option.some.injEq]
      rw [Ledger.read_iff _ _ _ (by simp [readOne]),Whole.common_iff]
      simp only [live,ne_eq,not_false_eq_true,false_and,false_or,true_and]
      have each (r : Row) (hr : r ∈ s) := project r
        (((reg.criterion s).mp yes r).mp hr) n
      exact ⟨fun h r hr => (each r hr).mp (h r hr),fun h r hr => (each r hr).mpr (h r hr)⟩

theorem scalar (i : Nat) (r : Row) (n : Nat) :
    inspectOne i r = readOne n ↔ r.get? i = some n := by
  cases h : r.get? i <;> simp [inspectOne,h,readOne]

theorem at_one (k : Guard) (v : Facts) (s : Sheet) (old : Whole.Rule)
    (h : Agrees (k v) old) :
    (accepts (k v) s = true ↔ Whole.valid old s = true) ∧
    (∀ n, answer (k v) s = some (readOne n) ↔ Whole.answer (.ok old) s = some n) :=
  ⟨h.1 _,h.2 _⟩

end After
