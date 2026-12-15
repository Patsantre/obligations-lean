import Audit.BookSanctionExact
import Audit.DeliveryParagraphs
import Audit.InterestPaymentEvidence
import Audit.FullDamagesFiles

namespace Obligations.Audit.BookLoss
open Consistency Composition BookPayments BookReadings CourtOffsetConsistency
open CalendarPaymentSanctions CourtInterestSettlement Damages
open Surety (Moment)
variable {K P : Type} [DecidableEq K] [DecidableEq P]
open BookSanctions
variable (q : BookSanctions.Case K P) (ok : valid q)

def baseline : Assessment (File K P) Unit :=
  ⟨q.interest.history.file,q.interest.cut,q.interest.knownThrough,()⟩

abbrev full := FullDamagesFiles.model K P (K × Nat)

theorem supported : (full (K := K) (P := P)).admissible (baseline q) := by
  obtain ⟨ref,_,clock,complete,_,start,_,absent,_,limit,terms,_⟩ := ok.1
  rw [← ref] at start
  exact ⟨terms,limit,absent,start,clock,complete⟩

def raw := q.interest.history.file.entries q.interest.cut q.interest.knownThrough

def position : FullDamagesFiles.Position K :=
  (raw q).map fun _ => (q.interest.history.loss,q.interest.history.loss.net - (payments q).damages)

theorem all_totals {rows} (read : raw q = .ok rows) :
    InterestPaymentEvidence.totals rows = payments q :=
  InterestPaymentEvidence.checked_totals (ledger q ok) read

theorem computed :
    FullDamagesFiles.position (baseline q).history q.interest.cut q.interest.knownThrough =
      position q := by
  unfold position FullDamagesFiles.position
  change (do
    let rows ← raw q
    let loss ← q.interest.history.file.assessLoss rows q.interest.cut q.interest.knownThrough
    pure (loss,loss.net - sumCredits rows .paidDamages)) = _
  cases e : raw q with
  | error err => rfl
  | ok rows =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,rest,_,_,loss⟩ := ok.1
    have eq := ReceiptHistory.selected_from_all _ _ _ _ e rest
    rw [eq] at loss
    have h : q.interest.history.file.assessLoss rows q.interest.cut
        q.interest.knownThrough = .ok q.interest.history.loss := by
      rw [← DeliveryParagraphs.restoration_valuation]
      exact loss
    have paid : sumCredits rows .paidDamages = (payments q).damages :=
      congrArg AmountsDue.damages (all_totals q ok e)
    simp [bind,Except.bind,h,paid,Except.map,pure,Except.pure]

theorem exact_result (x : FullDamagesFiles.Position K) :
    Witness full (baseline q) x ↔ x = position q := by
  rw [FullDamagesFiles.witness_exact _ (supported q ok),← computed q ok]
  rfl

theorem legacy (a : FullDamagesConsistency.History K P) (same : a.file = q.interest.history.file)
    (v : (FullDamagesConsistency.model K P (K × Nat)).admissible
      ⟨a,q.interest.cut,q.interest.knownThrough,()⟩) (x : Loss × Nat) :
    Witness (FullDamagesConsistency.model K P (K × Nat))
      ⟨a,q.interest.cut,q.interest.knownThrough,()⟩ x ↔ .ok x = position q := by
  have eq := (FullDamagesFiles.legacy_exact _ v Prod.mk x).2
  rw [same] at eq
  exact eq.trans (exact_result q ok _)

end Obligations.Audit.BookLoss
