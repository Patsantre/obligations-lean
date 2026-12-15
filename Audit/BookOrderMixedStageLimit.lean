import Audit.BookOrderMixedStageSupport
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I J : Type} [DecidableEq P]
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace Proceedings
open Setoff SetoffOrderAgreement

variable {a : Archive P} {rows : List (Notice String)}
variable (ds : I → Draft a rows) (policy : Policy P) (vs : I → Input P)
  (edge : I → I → Bool) (rules : J → Constraint)
local notation "F" => fits ds policy vs edge rules
local notation "K" => keyOf vs (reference ∘ vs)
local notation "T" => proposed ds policy
local notation "S" => slice ds policy vs edge rules

variable (b : Discharge.Book String P) (ns : List (Setoff.Notice P)) (seen : Moment)

theorem stabilization105 (h : filed ds policy vs) :
    ∃ (ids : List I) (js : List J), ∀ (is' : List I) (js' : List J),
      (∀ i ∈ ids, i ∈ is') → (∀ j ∈ js, j ∈ js') →
      ∀ {C V E : Type} [DecidableEq V] (cs : List C) (view : Setoff.Result P → C → Except E V),
      (robust cs view b ns seen a.journal rows vs edge rules is' js' = some true ↔
        JointlyRealizable (model cs view b ns seen ds policy vs edge rules)) ∧
      ∀ v, diagnose cs view b ns seen a.journal rows vs edge rules is' js' = some v ↔
        meaning cs view b ns seen ds policy vs edge rules v := by
  obtain ⟨ids,js,ok⟩ := finiteResponses ds policy vs edge rules b ns seen h
  refine ⟨ids,js,?_⟩
  intro is' js' hi hj C V E inst cs view
  have full := ok is' js' hi hj
  exact ⟨robustSupported cs view b ns seen ds policy vs edge rules h is' js' full,
    diagnosisSupported cs view b ns seen ds policy vs edge rules h is' js' full⟩


variable {C V E : Type} [DecidableEq V] (cs : List C) (view : Setoff.Result P → C → Except E V)

theorem cofinal105 (h : filed ds policy vs) :
    JointlyRealizable (model cs view b ns seen ds policy vs edge rules) ↔
      ∀ (ids : List I) (js : List J), ∃ (is' : List I) (js' : List J),
        (∀ i ∈ ids, i ∈ is') ∧ (∀ j ∈ js, j ∈ js') ∧
        robust cs view b ns seen a.journal rows vs edge rules is' js' = some true := by
  obtain ⟨xs,ys,ok⟩ := stabilization105 ds policy vs edge rules b ns seen h
  constructor
  · intro joint ids js
    exact ⟨xs ++ ids,ys ++ js,fun _ m => List.mem_append_of_mem_right _ m,
      fun _ m => List.mem_append_of_mem_right _ m,
      (ok _ _ (fun _ m => List.mem_append_of_mem_left _ m)
        (fun _ m => List.mem_append_of_mem_left _ m) cs view).1.mpr joint⟩
  intro pass
  obtain ⟨is',js',hi,hj,yes⟩ := pass xs ys
  exact (ok is' js' hi hj cs view).1.mp yes


def fullReading :=
  ∃ r, F r ∧ ∃ x, Certified b ns seen r x ∧
    ∀ u, F u → ∀ y, responds b ns seen u y →
      ∃ z, y = .ok z ∧ ∀ c, ∃ v, view x c = .ok v ∧ view z c = .ok v

theorem allQuestions :
    fullReading ds policy vs edge rules b ns seen view ↔
      ∀ qs : List C, JointlyRealizable (model qs view b ns seen ds policy vs edge rules) := by
  constructor
  · rintro ⟨r,m,x,cert,all⟩ qs
    rw [joint_exact]
    refine ⟨r,m,x,cert,?_⟩
    intro u k y n
    obtain ⟨z,eq,each⟩ := all u k y n
    exact ⟨z,eq,fun c _ => each c⟩
  intro pass
  obtain ⟨r,m,x,cert,all⟩ := (joint_exact ..).mp (pass [])
  refine ⟨r,m,x,cert,?_⟩
  intro u k y n
  obtain ⟨z,eq,_⟩ := all u k y n
  refine ⟨z,eq,?_⟩
  intro c
  obtain ⟨_,_,_,_,one⟩ := (joint_exact ..).mp (pass [c])
  obtain ⟨a,ea,va⟩ := one r m _ ((certified ..).mpr cert)
  obtain ⟨d,ed,vd⟩ := one u k y n
  cases ea
  cases eq
  cases ed
  obtain ⟨v,p,q⟩ := va c (.head _)
  obtain ⟨w,l,t⟩ := vd c (.head _)
  cases Except.ok.inj (p.symm.trans l)
  exact ⟨v,q,t⟩

theorem unrestrictedReading105 (h : filed ds policy vs) :
    fullReading ds policy vs edge rules b ns seen view ↔
      ∀ (qs : List C) (ids : List I) (js : List J), ∃ (is' : List I) (js' : List J),
        (∀ i ∈ ids, i ∈ is') ∧ (∀ j ∈ js, j ∈ js') ∧
        robust qs view b ns seen a.journal rows vs edge rules is' js' = some true := by
  rw [allQuestions]
  exact forall_congr' (fun qs => cofinal105 ds policy vs edge rules b ns seen qs view h)

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
