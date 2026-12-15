import Audit.BookOrderMixedStageJoint
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I J : Type} [DecidableEq P]
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace Proceedings
open Setoff SetoffOrderAgreement

variable {C V E : Type} [DecidableEq V]
variable (cs : List C) (view : Setoff.Result P → C → Except E V)

def agrees (out : Setoff.Result P) (y : Response P) :=
  ∃ z, y = .ok z ∧ ∀ c ∈ cs, ∃ v, view out c = .ok v ∧ view z c = .ok v

def equal (u v : Except E V) : Bool :=
  match u,v with
  | .ok x,.ok y => decide (x = y)
  | _,_ => false

def compareWith (out : Setoff.Result P) : Response P → Bool :=
  acceptResult fun z => cs.all (fun c => equal (view out c) (view z c))

theorem compare_exact (out : Setoff.Result P) (y : Response P) :
    compareWith cs view out y = true ↔ agrees cs view out y := by
  have eq (u v : Except E V) : equal u v = true ↔ ∃ x, u = .ok x ∧ v = .ok x := by
    cases u <;> cases v <;> simp [equal,eq_comm]
  cases y <;> simp [compareWith,agrees,acceptResult,List.all_eq_true,eq]

variable (b : Discharge.Book String P) (ns : List (Setoff.Notice P)) (seen : Moment)
variable {a : Archive P} {rows : List (Notice String)}
variable (ds : I → Draft a rows) (policy : Policy P) (vs : I → Input P)
  (edge : I → I → Bool) (rules : J → Constraint)
local notation "F" => fits ds policy vs edge rules
local notation "T" => responds b ns seen

def model : Model Unit Unit Relation Unit (Response P) (Setoff.Result P) where
  admissible _ := True
  possible _ out := ∃ r, F r ∧ Certified b ns seen r out
  derives _ r _ y := F r ∧ T r y
  satisfies out _ y := agrees cs view out y
  gap _ _ := False

theorem joint_exact :
    JointlyRealizable (model cs view b ns seen ds policy vs edge rules) ↔
      ∃ r, F r ∧ ∃ out, Certified b ns seen r out ∧
        ∀ u, F u → ∀ y, T u y → agrees cs view out y := by
  constructor
  · intro h
    obtain ⟨out,⟨r,fit,cert⟩,all⟩ := h ⟨(),⟨0,0⟩,⟨0,0⟩,()⟩ trivial
    exact ⟨r,fit,out,cert,fun u k y m => all u () y ⟨k,m⟩⟩
  rintro ⟨r,fit,out,cert,all⟩ _ _
  exact ⟨out,⟨r,fit,cert⟩,fun u _ y m => all u m.1 y m.2⟩

def robust (db : Journal String P) (log : List (Notice String)) (vs : I → Input P)
    (edge : I → I → Bool) (rules : J → Constraint) (ids : List I) (js : List J) :=
  let checkOne := fun test => audit db log vs edge (includeCheck b ns seen rules test)
      ids (none :: js.map some)
  let safe := fun out =>
    !(checkOne (fun y => !(compareWith cs view out y))).getD true
  checkOne (acceptResult safe)

theorem robustSupported (h : filed ds policy vs) (ids : List I) (js : List J)
    (complete : supportsAll b ns seen ds policy vs edge rules ids js) :
    robust cs view b ns seen a.journal rows vs edge rules ids js = some true ↔
      JointlyRealizable (model cs view b ns seen ds policy vs edge rules) := by
  unfold robust
  dsimp only
  rw [certificateSupported _ _ _ _ _ _ _ _ ids js complete,joint_exact]
  apply exists_congr
  intro r
  apply and_congr_right
  intro _
  apply exists_congr
  intro out
  apply and_congr_right
  intro _
  have ok : ready a.journal rows vs ids = true := by simp [ready,read_filed ds policy vs h]
  let test := fun y => !(compareWith cs view out y)
  have no : (!(audit a.journal rows vs edge (includeCheck b ns seen rules test)
      ids (none :: js.map some)).getD true) = true ↔
      ¬ audit a.journal rows vs edge (includeCheck b ns seen rules test)
        ids (none :: js.map some) = some true := by
    cases e : mutually a.journal rows vs ids edge <;> simp [audit,ok,e]
  rw [no,complete]
  constructor
  · intro bad u fit y m
    apply (compare_exact ..).mp
    cases e : compareWith cs view out y with
    | true => rfl
    | false => exact (bad ⟨u,fit,y,m,by simp [test,e]⟩).elim
  rintro all ⟨u,fit,y,m,err⟩
  simp [test,(compare_exact ..).mpr (all u fit y m)] at err

theorem robust105 (h : filed ds policy vs) (ids : List I) (js : List J)
    (ci : ∀ i, i ∈ ids) (cj : ∀ j, j ∈ js) :
    robust cs view b ns seen a.journal rows vs edge rules ids js = some true ↔
      JointlyRealizable (model cs view b ns seen ds policy vs edge rules) :=
  robustSupported cs view b ns seen ds policy vs edge rules h ids js
    (response105 b ns seen ds policy vs edge rules h ids js ci cj)

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
