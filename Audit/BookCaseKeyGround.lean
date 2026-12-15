import Audit.BookCaseKeyEvidence
namespace Obligations.Audit.BookCaseKey
open BookFill BookFill.Intake BookReadings AssignedSetoff
open Surety (Moment)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
variable {P B T : Type} [DecidableEq P] [DecidableEq B] [DecidableEq T]
open Consistency Composition BookSetoffIntake
open BookPositive BookSemantic BookUnified BookLedger Versions Versions.Catalog
variable {I K : Type}
open IndependentGuarantee.BeneficiaryLiability (Shares)
open BookSync (mainRow readSheet legal hearingOf lossOf effects)
variable (zs : I → Desk.Form String B) (held : I → Bool) (keys : I → K)
  (docs : I → Evidence String T) (a : Input) (d : Int)
def grounded :=
  ∃ (o : SheetFor a) (k : Register) (index : K → Option (AssignedSetoff.Result String)) (ps : I → Packet String B)
      (xs : I → FinalAnswers String) (c : Option I → Option Nat) (b : Option I → Shares),
    let refs := includeBase (fun i => receipt (ps i))
    let rows := BookSync.extend (readSheet a o) (fun i => row (ps i) (held i))
    BookLedger.result a d o ∧ faithful zs keys index ∧ exactRegister refs rows k ∧
    resolved refs rows c b ∧ c none = awards o true ∧ bankAt o = BookBankGap.sheet (b none) (0,0) ∧
    effects (BookSanctionTests.ctx BookSanctionTests.policy) (c none) (resultAt o) ∧
    ∀ i, validForm (ps i) (zs i) ∧ (∃ y, solves (ps i).fin (docs i) (ps i).terms y) ∧
      BookPositive.fits zs docs a o i (xs i) ∧
      accounting (ps i) (c (some i)) ∧
      BookBank.coherent (ps i).bank.ledger (ps i).bank.candidate (ps i).bank.rates (ps i).bank.award ∧
      (∃ r, effects (ps i).q (c (some i)) r) ∧
      BookBankGap.possible (Origin.bankData (ps i).bank) (ps i).difference sarbash
        (BookSync.report (ps i) (b (some i)))


theorem document105 : grounded zs held keys docs a d ↔ full zs held keys docs a d := by
  have refEq (ps : I → Packet String B) (valid : ∀ i, validForm (ps i) (zs i)) :
      (fun i => receipt (ps i)) = fun i => fromPacket (ps i) :=
    funext fun i => (from_receipt _ _ (valid i)).trans (trace _ _ (valid i)).symm
  constructor
  · rintro ⟨o,k,u,ps,xs,c,b,res,idx,reg,r,award,loss,base,all⟩
    rw [refEq ps (fun i => (all i).1)] at reg r
    exact ⟨o,k,u,ps,xs,c,b,res,idx,reg,r,award,loss,base,fun i =>
      ⟨(all i).1,(all i).2.1,(all i).2.2.1,(all i).2.2.2.2.2⟩⟩
  rintro ⟨o,k,u,ps,xs,c,b,res,idx,reg,r,award,loss,base,all⟩
  rw [← refEq ps (fun i => (all i).1)] at reg r
  refine ⟨o,k,u,ps,xs,c,b,res,idx,reg,r,award,loss,base,?_⟩
  intro i
  obtain ⟨valid,y,fit,decisions,shares⟩ := all i
  have verified := ((usable_exact _).mp valid.2.2).2.1.1
  exact ⟨valid,y,fit,(till_proof _ _ valid _).mpr ((BookSync.recompute _ _ verified).mp decisions),
    (BookBank.coherent_iff ..).mpr (ps i).bank.checked,decisions,shares⟩

theorem exact105 [DecidableEq K] (ha : BookSemantic.model.admissible a) (ids : List I)
    (cover : ∀ i, i ∈ ids) :
    check zs held keys docs a d ids = true ↔ grounded zs held keys docs a d :=
  (check105 _ _ _ _ _ _ ha ids cover).trans (document105 ..).symm

end Obligations.Audit.BookCaseKey
