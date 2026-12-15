import Audit.BookSanctionModel

namespace Obligations.Audit.BookSanctions
open Consistency Composition BookPayments BookReadings CourtOffsetConsistency
open CalendarPaymentSanctions CourtInterestSettlement Damages
open Surety (Moment)
variable {K P : Type} [DecidableEq K] [DecidableEq P]
variable (q : Case K P) (ok : valid q)

def reconciled (y : DefaultInterest.Claims K P) (x : Result) : Prop :=
  let h := q.interest.history
  let p := payments q
  match x.choice with
  | none => x.combined = none ∧ x.offsetOnly = none ∧ gap q .court
  | some n => ∃ i d pair final,
    y.interest = .ok i ∧ y.damages = .ok d ∧ x.offsetOnly = some pair ∧
    x.combined = some final ∧
    i+d = max h.accrual.amount h.loss.net - (p.interest+p.damages) ∧
    pair.1+pair.2 = max n h.loss.net - (p.penalty+p.damages) ∧
    final.total = max (h.accrual.amount+n) h.loss.net - p.total

theorem agree (y : DefaultInterest.Claims K P) (x : Result)
    (v : (DefaultInterestConsistency.model K P).possible q.interest y)
    (w : Witness (model q) (atDate q) x) : reconciled q y x := by
  obtain ⟨a,g⟩ := (witness_iff ..).mp w
  have f := g .offset
  have z := g .combined
  cases e : x.choice with
  | none =>
    simp only [law,reconciled,e] at f z ⊢
    rw [e] at a
    exact ⟨z,f,a.1.1,a.1.2.1,a.1.2.2.1⟩
  | some n =>
    simp only [law,reconciled,e] at f z ⊢
    obtain ⟨p,hp,pw⟩ := f
    obtain ⟨i,d,ei,ed,et⟩ := v.2
    exact ⟨i,d,p,settled q n,ei,ed,hp,z.1,et,pw.1.2,total q n⟩

end Obligations.Audit.BookSanctions
