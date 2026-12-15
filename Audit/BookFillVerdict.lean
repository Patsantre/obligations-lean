import Audit.BookFillWindow
namespace Obligations.Audit.BookFill
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party X : Type} {V : X → Type}
open PaymentAllocation
open PartialPerformanceConsistency (partialOffer Outcome)
open DatedPaymentConsistency (datedPayment)
variable (p : ConsecutivePayments Id Party) (b other : Nat) (c : BookPayments.Contract)
variable (terms : Terms) (xs : Lawsuits Id Party) (r : Profile)
  (o : Full (kind V)) (a n : Nat)
variable [DecidableEq Id] [DecidableEq Party] (out : PostedPayments Id Party)
  (cut : Moment) (day amount : Nat) (s : Supply Id Party (kind V) remaining)
local notation "D" => rest terms (plus p b other c s)
local notation "R" => refsAt (location p cut day D)
local notation "W" => whole p out a b other cut day amount D

def part := (c.basis .first).Applies311 ∧ 0 < p.suretyPayment.amount ∧ p.suretyPayment.amount < b
def permit := ∃ src, (c.basis .first).permits src (offer p b c).history.offer

noncomputable def verdict : Outcome := by
  letI := Classical.propDecidable
  exact if part p b c then
    if permit p b c then .acceptanceRequired else .refusalAllowed
  else .outside311

theorem right (x : Outcome) :
    Witness partialOffer (offer p b c) x ↔ x = verdict p b c := by
  have act : ((c.basis .first).Applies311 ∧ (offer p b c).history.offer.IsPart) ↔ part p b c := by
    unfold part
    apply and_congr_right
    intro _
    change (0 < min p.suretyPayment.amount b ∧ min p.suretyPayment.amount b < b) ↔ _
    omega
  have det (y : Outcome) (w : Witness partialOffer (offer p b c) y) : y = verdict p b c := by
    unfold verdict
    cases y with
    | outside311 => exact (if_neg (fun h => w.1 (act.mpr h))).symm
    | refusalAllowed =>
      obtain ⟨ap,h,no⟩ := w.1
      rw [if_pos (act.mp ⟨ap,h⟩),if_neg (show ¬permit p b c from fun ⟨src,yes⟩ => no src yes)]
    | acceptanceRequired =>
      obtain ⟨ap,h,yes⟩ := w.1
      rw [if_pos (act.mp ⟨ap,h⟩),if_pos (show permit p b c from yes)]
  obtain ⟨y,w⟩ := PartialPerformanceConsistency.partialOffer_realizable (offer p b c) (clock p 0 b)
  exact ⟨det x,fun e => (e.trans (det y w).symm).symm ▸ w⟩

noncomputable def fullRecord (tail : (k : X) → V k) : Full (kind V)
  | .inl k => record p a b other n k
  | .inr none => verdict p b c
  | .inr (some k) => tail k

theorem seven_test (ord : b ≤ a) (ok : matchesLast p out b) (tail : (k : X) → V k)
    (keys : List (BookSuretyPayment.Key ⊕ Option X)) :
    passesTest R (BookColumns.plan R W) r ⟨stamp cut day xs,chosen,keys⟩ := by
  let t := summaryOf out cut day xs
  have le := ((range cut day amount t _).mp (endpoints cut day amount t (summary_ok out cut day xs).2).1)
  have both := seven_rows p b other c terms xs r (fullRecord p b other c a (lo amount t) tail)
    a (lo amount t) out cut day amount s ord ok le rfl ((right p b c _).mpr rfl)
  exact BookColumns.subset R W _ _ _ _ (fun i h => (both i h).1) (fun i h => (both i h).2) keys

end Obligations.Audit.BookFill
