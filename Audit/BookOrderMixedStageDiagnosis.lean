import Audit.BookOrderMixedStageConflict
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I J : Type} [DecidableEq P]
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace Proceedings
open Setoff SetoffOrderAgreement

inductive Verdict where
  | noOrder | postingError | observationError | disagreement | uniform
  deriving DecidableEq, Repr

variable {C V E : Type} [DecidableEq V] (cs : List C) (view : Setoff.Result P → C → Except E V)
variable (b : Discharge.Book String P) (ns : List (Setoff.Notice P)) (seen : Moment)
def postingFailed : Response P → Bool
  | .error _ => true
  | .ok _ => false
def missingValue (out : Setoff.Result P) :=
  cs.any fun c => match view out c with
    | .ok _ => false
    | .error _ => true

theorem missing_exact (out : Setoff.Result P) :
    missingValue cs view out = true ↔ ∃ c ∈ cs, ∃ e, view out c = .error e := by
  rw [missingValue,List.any_eq_true]
  apply exists_congr
  intro c
  apply and_congr_right
  intro _
  cases view out c <;> simp

def diagnose (db : Journal String P) (log : List (Notice String)) (vs : I → Input P)
    (edge : I → I → Bool) (rules : J → Constraint) (ids : List I) (js : List J) : Option Verdict :=
  let has := fun test => decide (audit db log vs edge (includeCheck b ns seen rules test)
      ids (none :: js.map some) = some true)
  if !ready db log vs ids then none
  else if ¬ (has (fun _ => true) = true) then some .noOrder
  else if has postingFailed then some .postingError
  else if has (acceptResult (missingValue cs view)) then some .observationError
  else if robust cs view b ns seen db log vs edge rules ids js = some true then some .uniform
  else some .disagreement

theorem diagnosis_missing (db : Journal String P) (log : List (Notice String)) (vs : I → Input P)
    (edge : I → I → Bool) (rules : J → Constraint) (ids : List I) (js : List J) :
    diagnose cs view b ns seen db log vs edge rules ids js = none ↔ ready db log vs ids = false := by
  cases h : ready db log vs ids
  · simp [diagnose,h]
  simp only [diagnose,h,Bool.not_true,Bool.false_eq_true,if_false]
  repeat' first | split | simp only [reduceCtorEq,iff_self] | trivial

variable {a : Archive P} {rows : List (Notice String)}
variable (ds : I → Draft a rows) (policy : Policy P) (vs : I → Input P)
  (edge : I → I → Bool) (rules : J → Constraint)
local notation "Live" => live b ns seen ds policy vs edge rules
local notation "Fail" => failed b ns seen ds policy vs edge rules
local notation "Bad" => unreadable cs view b ns seen ds policy vs edge rules
local notation "Diff" => conflict cs view b ns seen ds policy vs edge rules

def meaning : Verdict → Prop
  | .noOrder => ¬ Live
  | .postingError => Live ∧ Fail
  | .observationError => Live ∧ ¬ Fail ∧ Bad
  | .disagreement => Live ∧ ¬ Fail ∧ ¬ Bad ∧ Diff
  | .uniform => JointlyRealizable (model cs view b ns seen ds policy vs edge rules)

theorem diagnosisSupported (h : filed ds policy vs) (ids : List I) (js : List J)
    (complete : supportsAll b ns seen ds policy vs edge rules ids js) (v : Verdict) :
    diagnose cs view b ns seen a.journal rows vs edge rules ids js = some v ↔
      meaning cs view b ns seen ds policy vs edge rules v := by
  have ok : ready a.journal rows vs ids = true := by simp [ready,read_filed ds policy vs h]
  let has := fun test => audit a.journal rows vs edge (includeCheck b ns seen rules test)
      ids (none :: js.map some) = some true
  have l : has (fun _ => true) ↔ Live := by
    simp only [has,complete (fun _ => true),and_true,live]
  have f : has postingFailed ↔ Fail := by
    simp only [has]
    rw [complete]
    constructor
    · rintro ⟨r,fit,(e|z),yes,pass⟩
      · exact ⟨r,fit,e,yes⟩
      contradiction
    rintro ⟨r,fit,e,yes⟩
    exact ⟨r,fit,.error e,yes,rfl⟩
  have u : has (acceptResult (missingValue cs view)) ↔ Bad := by
    simp only [has]
    simp only [certificateSupported _ _ _ _ _ _ _ _ ids js complete,missing_exact,unreadable]
  have pass := robustSupported cs view b ns seen ds policy vs edge rules h ids js complete
  simp only [has] at l f u
  simp only [diagnose,ok,Bool.not_true,Bool.false_eq_true,if_false]
  split <;> rename_i hl <;> simp only [decide_eq_true_eq,l] at hl
  · cases v <;> simp [meaning,hl,criterion]
  split <;> rename_i hf <;> simp only [decide_eq_true_eq,f] at hf
  · cases v <;> simp [meaning,hf,criterion,Classical.not_not.mp hl]
  split <;> rename_i hu <;> simp only [decide_eq_true_eq,u] at hu
  · cases v <;> simp [meaning,hf,hu,criterion,Classical.not_not.mp hl]
  split <;> rename_i hv <;> simp only [pass] at hv
  · have eq := (criterion ..).mp hv
    cases v <;> simp [meaning,hv,hf,hu,eq.1,eq.2.2.2]
  have yes := Classical.not_not.mp hl
  have diff : Diff := Classical.byContradiction fun no =>
    hv ((criterion ..).mpr ⟨yes,hf,hu,no⟩)
  cases v <;> simp [meaning,hv,yes,hf,hu,diff]

theorem diagnosis105 (h : filed ds policy vs) (ids : List I) (js : List J)
    (ci : ∀ i, i ∈ ids) (cj : ∀ j, j ∈ js) (v : Verdict) :
    diagnose cs view b ns seen a.journal rows vs edge rules ids js = some v ↔
      meaning cs view b ns seen ds policy vs edge rules v :=
  diagnosisSupported cs view b ns seen ds policy vs edge rules h ids js
    (response105 b ns seen ds policy vs edge rules h ids js ci cj) v

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
