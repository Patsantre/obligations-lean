import Audit.CreditMoneyBook
import Audit.PaymentParagraphSearch

namespace Obligations.Audit.CreditMoneySearch
open CreditMoney PaymentAllocation PaymentDischargeConsistency PaymentParagraphSearch
open ParagraphFields ParagraphFieldSearch Surety Consistency

def allocation (used : Nat) (s : Amounts) (_ : Account → Nat) :=
  decide (s.first = used ∧ s.second = 0)

def accounts (n unused other : Nat) (_ : Amounts) (o : Account → Nat) :=
  decide (o (.debt .first) = n ∧ o (.debt .second) = other ∧ o .unapplied = unused)

def search (t : Moment) (cap cash other used n unused : Nat) :=
  let h := (assessment t cap cash other).history
  survivors [()] (rows (supportedOrders h [.only .first] (allocation used))
    (supportedOrders h [.only .first] (accounts n unused other))) (fun _ => none)

theorem exact (t : Moment) (cap cash other used n unused : Nat) :
    (∃ o, o ∈ search t cap cash other used n unused) ↔
      Composition.Witness combined (assessment t cap cash other) (result used n unused other) := by
  have v := observed_payment_exact (assessment t cap cash other) [.only .first] (fun _ => none)
    (allocation used) (accounts n unused other) (by
      intro k hk
      simp at hk
      subst k
      exact valid t cap cash other)
  unfold search
  rw [v]
  constructor
  · rintro ⟨k,hk,_,⟨x,y⟩,out,w,l,r⟩
    simp at hk
    simp [allocation] at l
    simp [accounts] at r
    obtain ⟨rfl,rfl⟩ := l
    subst k
    have e : out = (result x n unused other).2 := by
      funext i
      cases i with
      | debt side => cases side; exact r.1; exact r.2.1
      | unapplied => exact r.2.2
    rw [e] at w
    exact w
  intro w
  exact ⟨.only .first,by simp,by simp [extendsReport],_,_,w,
    by simp [allocation,result],by simp [accounts,result]⟩

open CreditOperationBalance CreditOperationReview CreditMoneyBook

theorem fromBook {P : Type} [DecidableEq P] (b : Discharge.Book String P)
    (k : Discharge.Target String P) (t : Moment) (vs : List (BatchCounterBands.Posting P))
    (cert : certified b k t vs) (c : Delay.Case String P) (r : Breakdown)
    (n unused other : Nat) (hist : b.history k t t = .ok c)
    (report : assess b k t vs = .ok r) (rem : b.remaining k t t = .ok n)
    (checked : review b k t vs = .ok (some unused)) :
    (∃ o, o ∈ search t (capacity c t) r.recorded other r.credited n unused) ↔
      n = 0 ∨ unused = 0 :=
  (CreditMoneySearch.exact ..).trans
    (CreditMoneyBook.compare b k t vs cert c r n unused other hist report rem checked)

end Obligations.Audit.CreditMoneySearch
