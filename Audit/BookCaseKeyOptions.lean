import Audit.BookCaseKeyCheck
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

variable [DecidableEq K]

def screen (refs : I → Ref) (ids : List I) :=
  decide (d ∈ solutions a.history.rows) &&
  ids.all (fun i => onTime (before a).date (before a).assignment.retained (zs i).fin) &&
  ids.all (fun i => decide (inspect (zs i).fin (docs i) = none)) &&
  ids.all (fun i => ids.all (fun j =>
    decide (keys i = keys j → (zs i).fin.assignment = (zs j).fin.assignment))) &&
  batch (includeBase refs) (inputs zs held d) (withBase ids)

theorem screen_exact (refs : I → Ref) (ids : List I) (cover : ∀ i, i ∈ ids) :
    screen zs held keys docs a d refs ids = true ↔ criterion zs held keys docs a d refs := by
  simp only [screen,criterion,Bool.and_eq_true,check_forms _ _ _ _ ids cover,
    List.all_eq_true,decide_eq_true_eq,time_exact,supported_exact,index_exact]
  constructor
  · rintro ⟨⟨⟨⟨mem,t⟩,auth⟩,idx⟩,ok⟩
    exact ⟨mem,fun i => t i (cover i),fun i => auth i (cover i),
      fun i j => idx i (cover i) j (cover j),ok⟩
  rintro ⟨mem,t,auth,idx,ok⟩
  exact ⟨⟨⟨⟨mem,fun i _ => t i⟩,fun i _ => auth i⟩,fun i _ j _ => idx i j⟩,ok⟩

def check := screen zs held keys docs a d (byFile zs)

theorem check105 (ha : BookSemantic.model.admissible a) (ids : List I) (cover : ∀ i, i ∈ ids) :
    check zs held keys docs a d ids = true ↔ full zs held keys docs a d :=
  (screen_exact _ _ _ _ _ _ _ ids cover).trans (full_iff _ _ _ _ _ _ ha).symm

theorem earlier (ha : BookSemantic.model.admissible a) (ids : List I) (cover : ∀ i, i ∈ ids) :
    screen zs held keys docs a d byFacts ids = true ↔ BookSync.check zs held keys docs a d ids = true :=
  (screen_exact _ _ _ _ _ _ _ ids cover).trans ((prior _ _ _ _ _ _ ha).symm.trans
    (BookSync.check105 _ _ _ _ _ _ ha ids cover).symm)

def options (ids : List I) :=
  (solutions a.history.rows).filter (fun n => check zs held keys docs a n ids)

theorem list_exact (ha : BookSemantic.model.admissible a) (ids : List I) (cover : ∀ i, i ∈ ids) :
    d ∈ options zs held keys docs a ids ↔ full zs held keys docs a d := by
  rw [options,List.mem_filter,check105 _ _ _ _ _ _ ha ids cover]
  exact and_iff_right_of_imp (fun h => ((full_iff _ _ _ _ _ _ ha).mp h).1)

end Obligations.Audit.BookCaseKey
