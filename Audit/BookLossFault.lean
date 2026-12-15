import Audit.BookLossExact
import Audit.LossReview

namespace Obligations.Audit.BookLoss
open Consistency Composition BookPayments BookReadings CourtOffsetConsistency
open CalendarPaymentSanctions CourtInterestSettlement Damages
open Surety (Moment)
variable {K P : Type} [DecidableEq K] [DecidableEq P]
open BookSanctions
variable (q : BookSanctions.Case K P) (ok : valid q)
variable (u : Limit K)
open Paragraphs
variable (j : CreditorFaultConsistency.History K P)

def linked := LossReview.aligned (baseline q).history q.interest.history.restored
  q.interest.cut q.interest.knownThrough j

theorem fault_registered :
    Specializes (CreditorFaultConsistency.model K P) (entry ⟨.liability,12⟩).statement :=
  .typeArg K (.typeArg P (.arg (inferInstance : DecidableEq K)
    (.arg (inferInstance : DecidableEq P) .direct)))

def finding := (j.basis.power,j.net-q.interest.history.loss.net)

theorem fault (link : linked q j) :
    Witness (CreditorFaultConsistency.model K P) ⟨j,q.interest.cut,q.interest.knownThrough,()⟩
      (finding q j) ∧ q.interest.history.loss.net = j.order.remaining ∧
      j.prior + (finding q j).2 = j.order.base - q.interest.history.loss.net :=
  LossReview.credit _ _ _ _ _ ok.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2 j link

theorem incompatible (link : linked q j) (a : FullDamagesConsistency.History K P)
    (same : a.file = (baseline q).history) :
    ¬ (FullDamagesConsistency.model K P (K × Nat)).admissible
      ⟨a,q.interest.cut,q.interest.knownThrough,()⟩ := by
  intro v
  have empty : a.file.creditorConduct = [] := v.2.2.2.2.1
  rw [same] at empty
  have selected := link.1
  unfold LossReview.selected at selected
  rw [empty] at selected
  simp [CreditorConduct.select,pure,Except.pure,bind,Except.bind] at selected

def beforeReview : File K P :=
  {(baseline q).history with creditorConduct := []}

theorem prior_value (link : linked q j)
    (single : (baseline q).history.creditorConduct = [j.review]) :
    ∃ base, (beforeReview q).assessLoss q.interest.history.restored
        q.interest.cut q.interest.knownThrough = .ok base ∧ base.net = j.net ∧
      q.interest.history.loss = LossReview.reduce base (finding q j).2 := by
  obtain ⟨base,items,net⟩ := link.2.2.2.2
  have target : j.review.target = .allDamages := link.2.2.2.1.2.1
  have prior : (beforeReview q).itemize q.interest.history.restored
      q.interest.cut q.interest.knownThrough = .ok (base,j.prior) := by
    unfold beforeReview
    simp [File.itemize,single,target,CreditorConduct.select,List.forIn,List.forIn.loop,
      pure,Except.pure,bind,Except.bind] at items ⊢
    exact items
  refine ⟨base,?_,net,?_⟩
  · rw [File.assessLoss,prior]
    simp [beforeReview,CreditorConduct.select,pure,Except.pure,bind,Except.bind]
  · have eq := (fault q ok j link).2.1
    have d := (CreditorFaultConsistency.power_and_amount _ _ _ link.2.2.2.1).2.1
    rw [link.2.1,link.2.2.1] at d
    have adj : LossReview.adjustment (baseline q).history q.interest.cut q.interest.knownThrough
        base j.prior = .ok (finding q j).2 := by
      simp [LossReview.adjustment,link.1,net,d,finding,eq,bind,Except.bind]
    have read := (LossReview.assessed_iff ..).mpr ⟨base,j.prior,_,items,adj,rfl⟩
    exact Except.ok.inj (ok.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.symm.trans read)

theorem before_registered (link : linked q j)
    (single : (baseline q).history.creditorConduct = [j.review])
    (a : FullDamagesConsistency.History K P) (same : a.file = beforeReview q)
    (v : (FullDamagesConsistency.model K P (K × Nat)).admissible
      ⟨a,q.interest.cut,q.interest.knownThrough,()⟩) :
    ∃ base, Witness (FullDamagesConsistency.model K P (K × Nat))
      ⟨a,q.interest.cut,q.interest.knownThrough,()⟩ (base,j.net - (payments q).damages) ∧
      base.net = j.net ∧ q.interest.history.loss = LossReview.reduce base (finding q j).2 := by
  obtain ⟨base,read,net,loss⟩ := prior_value q ok j link single
  have rows : (beforeReview q).entries q.interest.cut q.interest.knownThrough = .ok a.entries := by
    rw [← same]
    exact (FullDamagesConsistency.file_evidence _ v).2
  have all : raw q = .ok a.entries := rows
  have paid : sumCredits a.entries .paidDamages = (payments q).damages :=
    congrArg AmountsDue.damages (all_totals q ok all)
  have rest := ReceiptHistory.selected_from_all (beforeReview q) _ _ _ rows
    (show (beforeReview q).entries q.interest.cut q.interest.knownThrough
      (fun c => c matches .restored _) = .ok q.interest.history.restored from
        ok.1.2.2.2.2.2.2.2.2.2.2.2.1)
  rw [rest] at read
  have fullRead : (beforeReview q).assessLoss a.entries q.interest.cut q.interest.knownThrough =
      .ok base := by
    rw [← DeliveryParagraphs.restoration_valuation]
    exact read
  refine ⟨base,?_,net,loss⟩
  rw [← paid,← net]
  exact LossReview.legacy _ _ _ _ _ rows fullRead a same v

end Obligations.Audit.BookLoss
