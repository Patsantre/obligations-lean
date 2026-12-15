import Audit.BookCaseKeyJoint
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
def full :=
  ∃ (o : SheetFor a) (k : Register) (index : K → Option (AssignedSetoff.Result String)) (ps : I → Packet String B)
      (xs : I → FinalAnswers String) (c : Option I → Option Nat) (b : Option I → Shares),
    let refs := includeBase (fun i => fromPacket (ps i))
    let rows := BookSync.extend (readSheet a o) (fun i => row (ps i) (held i))
    BookLedger.result a d o ∧ faithful zs keys index ∧ exactRegister refs rows k ∧
    resolved refs rows c b ∧ c none = awards o true ∧ bankAt o = BookBankGap.sheet (b none) (0,0) ∧
    effects (BookSanctionTests.ctx BookSanctionTests.policy) (c none) (resultAt o) ∧
    ∀ i, validForm (ps i) (zs i) ∧ (∃ y, solves (ps i).fin (docs i) (ps i).terms y) ∧
      BookPositive.fits zs docs a o i (xs i) ∧
      (∃ r, effects (ps i).q (c (some i)) r) ∧
      BookBankGap.possible (Origin.bankData (ps i).bank) (ps i).difference sarbash
        (BookSync.report (ps i) (b (some i)))

theorem complete105 : (∃ o k index, joint zs held keys docs a d o k index) ↔ full zs held keys docs a d := by
  constructor
  · rintro ⟨o,k,index,res,faith,ps,xs,reg,all⟩
    obtain ⟨c,b,r⟩ := complete_rows _ _ ((register_iff ..).mp ⟨_,reg⟩) (by
      intro j
      cases j with
      | none => exact BookSync.sheet_legal _ _ _ res
      | some i => exact BookSync.packet_legal _ _ (all i).1.2.2)
    have base := r.1 none
    refine ⟨o,k,index,ps,xs,c,b,res,faith,reg,r,base.2.2.1 _ rfl,
      BookSync.fill_sheet _ _ _ res _ base.2.1 base.2.2.2,?_,?_⟩
    · have e : c none = awards o true := base.2.2.1 _ rfl
      rw [e]
      exact BookSync.original_effects _ _ _ res
    intro i
    have h := r.1 (some i)
    have valid := ((usable_exact _).mp (all i).1.2.2).2.1.1
    have out := BookSync.fill_packet _ (held i) (all i).1.2.2 _ _ h.1 h.2.1 h.2.2.1 h.2.2.2
    exact ⟨(all i).1,(all i).2.1,(all i).2.2,(BookSync.recompute _ _ valid).mpr out.1,out.2⟩
  rintro ⟨o,k,index,ps,xs,_,_,res,faith,reg,_,_,_,_,all⟩
  exact ⟨o,k,index,res,faith,ps,xs,reg,fun i => ⟨(all i).1,(all i).2.1,(all i).2.2.1⟩⟩


theorem full_iff (ha : BookSemantic.model.admissible a) :
    full zs held keys docs a d ↔ criterion zs held keys docs a d (byFile zs) :=
  (complete105 ..).symm.trans (joint_iff _ _ _ _ _ _ ha)

theorem preserves (ha : BookSemantic.model.admissible a)
    (h : BookSync.full zs held keys docs a d) : full zs held keys docs a d :=
  (full_iff _ _ _ _ _ _ ha).mpr (by_reference _ _ _ _ _ _ ((prior _ _ _ _ _ _ ha).mp h) _)

theorem common105 (ha : BookSemantic.model.admissible a) (same : ∀ i, fromForm (zs i) = primary) :
    full zs held keys docs a d ↔ BookSync.full zs held keys docs a d := by
  have eq : byFile zs = byFacts := funext same
  rw [full_iff _ _ _ _ _ _ ha,prior _ _ _ _ _ _ ha,eq]

theorem inherited (a : Input) (ha : BookSemantic.model.admissible a) (d : Int) :
    full (form actual) (Examples.locked false) version attached a d ↔
      d ∈ solutions a.history.rows ∧ d = 17 := by
  rw [common105 _ _ _ _ _ _ ha (by rintro ⟨n,b⟩; cases b <;> rfl),
    ← BookSync.complete105,BookSync.infinite105 _ ha]

end Obligations.Audit.BookCaseKey
