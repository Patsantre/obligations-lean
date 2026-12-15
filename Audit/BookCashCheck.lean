import Audit.BookCashSuccession

namespace Obligations.Audit.BookCash
open Consistency Composition PaymentAllocation DesignatedPayment BookWires BookRevaluation
open RecipientPayment ThirdPartyPayment
open Surety (Moment)
variable {K P I B L Q R : Type} {s : Sales K P I} [DecidableEq K] [DecidableEq B] [DecidableEq P]
variable (g : Dossier s B L) (p : Cash s Q R)
open BookRevaluation (Position)
open WireBook WireConsistency
variable (a z : Position) (days : Series)
open FundedSeries FundedSearch ThirdPartyCalendar
open ClaimTransfer.Bargain NoticeDiagnosis
open ReceiptCalendar (Demand)
variable {D : Type} [DecidableEq D] (r : Register D K P)
variable (ev : List (Attribution K P)) (qs : List (Observation P)) (ds : List Demand)

instance followDecidable : Decidable (follows g p z days r) := by
  unfold follows
  infer_instance

def paired :=
  ds.all (fun d => qs.any (fun q => q.cut == d.cut)) &&
  qs.all (fun q => ds.any (fun d => d.cut == q.cut))

theorem paired_iff : paired qs ds = true ↔ Covered qs ds := by
  simp [paired,Covered,List.all_eq_true,List.any_eq_true]

def accepts : CourtAwardRange.Awards → Option Nat → Bool
  | .openMinimum,none => true
  | .interval first last,some n => decide (first ≤ n ∧ n ≤ last)
  | _,_ => false

theorem accepts_iff (bounds : CourtAwardRange.Awards) (choice : Option Nat) :
    accepts bounds choice = true ↔ bounds.admits choice := by
  cases bounds <;> cases choice <;> simp [accepts,CourtAwardRange.Awards.admits]

def check (choice : Option Nat) : Option Bool := do
  if follows g p z days r ∧ paired qs ds = true then
    let bounds ← (BookSanctions.domain (docket g days)).toOption
    let v ← FundedCalendar.test (history g p a) r ev qs ds
    return accepts bounds choice && v
  else none

def certifiedResult (choice : Option Nat) :=
  follows g p z days r ∧ Covered qs ds ∧ joined g p a z days r ev qs ds choice

theorem check_exact (ok : inputs g p a z days) (choice : Option Nat) :
    check g p a z days r ev qs ds choice = some true ↔
      certifiedResult g p a z days r ev qs ds choice := by
  have cond : conditions g days := ok.2.2.2.2.2.2.2.2
  obtain ⟨bounds,read,range⟩ := BookSanctions.domain_exact (docket g days) cond.2.2.2.1
  unfold check certifiedResult
  by_cases f : follows g p z days r
  · by_cases c : paired qs ds = true
    · have cover := (paired_iff qs ds).mp c
      rw [joined_iff g p a z days r ev qs ds ok f cover,range]
      cases FundedCalendar.test (history g p a) r ev qs ds <;>
        simp [read,f,c,cover,Except.toOption,bind,Option.bind,pure,accepts_iff]
    · have no := mt (paired_iff qs ds).mpr c
      simp [c,no]
  · simp [f]

end Obligations.Audit.BookCash
