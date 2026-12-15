import Audit.CreditMoneyRegistry
import Audit.CreditMoneyBook

namespace Obligations.Audit.CreditMoneyReadings
open CreditMoneyRegistry PaymentDischargeConsistency Consistency Composition

structure Totals where
  credited : Nat
  due : Nat
  unused : Nat
  deriving DecidableEq, Repr

def totals (o : Output) : Totals :=
  ⟨o.1.first + o.1.second,o.2 (.debt .first) + o.2 (.debt .second),o.2 .unapplied⟩

def bookAnswer (x : Input) : Option Totals :=
  let a := totals (answer x .designated)
  let b := totals (answer x .whole)
  if a = b then some a else none

theorem amounts (used n unused : Nat) :
    totals (answer ⟨used,n,used+unused⟩ .designated) = ⟨used,n,unused⟩ ∧
    totals (answer ⟨used,n,used+unused⟩ .whole) =
      ⟨used + min n unused,n - min n unused,unused - min n unused⟩ := by
  simp [totals,answer,roomFor,frozen,CreditMoney.result]
  omega

theorem unresolved (used n unused : Nat) :
    bookAnswer ⟨used,n,used+unused⟩ = none ↔ 0 < n ∧ 0 < unused := by
  unfold bookAnswer
  simp only [(amounts used n unused).1,(amounts used n unused).2]
  simp
  omega

variable {I : Type}

def supports (h : File I) (t : Surety.Moment) (s : Reading) (v : I → Totals) :=
  ∃ o, Witness (model I) ⟨h,t,t,s⟩ o ∧ ∀ i, totals (o i) = v i

theorem fixed (h : File I) (t : Surety.Moment) (s : Reading) (v : I → Totals) :
    supports h t s v ↔ ∀ i, totals (answer (h i) s) = v i := by
  constructor
  · rintro ⟨o,w,eq⟩
    rw [(unique (I := I) ⟨h,t,t,s⟩ rfl o).mp w] at eq
    exact eq
  intro eq
  exact ⟨_,solution _ rfl,eq⟩

theorem uniform (h : File I) (t : Surety.Moment) (v : I → Totals) :
    (∃ s, supports h t s v) ↔
      (∀ i, totals (answer (h i) .designated) = v i) ∨
      (∀ i, totals (answer (h i) .whole) = v i) := by
  simp only [fixed]
  constructor
  · rintro ⟨s,w⟩
    cases s
    · exact .inl w
    · exact .inr w
  rintro (w|w)
  · exact ⟨.designated,w⟩
  · exact ⟨.whole,w⟩

theorem consensus (h : File I) (t : Surety.Moment) (v : I → Totals) :
    (∀ s, supports h t s v) ↔ ∀ i, bookAnswer (h i) = some (v i) := by
  simp only [fixed]
  constructor
  · intro w i
    simp [bookAnswer,w .whole i,w .designated i]
  intro w s i
  have eq := w i
  unfold bookAnswer at eq
  dsimp only at eq
  split at eq
  · rename_i same
    cases s
    · exact Option.some.inj eq
    · exact same.symm.trans (Option.some.inj eq)
  contradiction

end Obligations.Audit.CreditMoneyReadings
