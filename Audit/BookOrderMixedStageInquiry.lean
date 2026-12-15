import Audit.BookOrderMixedStagePivot
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I J : Type} [DecidableEq P]
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace Proceedings
open Setoff SetoffOrderAgreement

variable {C V E : Type} [DecidableEq V] (view : Setoff.Result P → C → Except E V)
variable (b : Discharge.Book String P) (ns : List (Setoff.Notice P)) (seen : Moment)
variable {a : Archive P} {rows : List (Notice String)}
variable (ds : I → Draft a rows) (policy : Policy P) (vs : I → Input P)
  (edge : I → I → Bool) (rules : J → Constraint)
local notation "F" => fits ds policy vs edge rules

def directed (db : Journal String P) (log : List (Notice String)) (vs : I → Input P)
    (edge : I → I → Bool) (rules : J → Constraint) (ids : List I) (js : List J)
    (e : Edge) (test : Setoff.Result P → Bool) :=
  audit db log vs edge (includeCheck b ns seen (ask rules e true) (acceptResult test))
    ids (none :: (none :: js.map some).map some) == some true

theorem directed105 (h : filed ds policy vs) (ids : List I) (js : List J)
    (ci : ∀ i, i ∈ ids) (cj : ∀ j, j ∈ js) (e : Edge) (test : Setoff.Result P → Bool) :
    directed b ns seen a.journal rows vs edge rules ids js e test = true ↔
      ∃ r, F r ∧ r e = true ∧ ∃ x, Certified b ns seen r x ∧ test x = true := by
  have full : ∀ j : Option J, j ∈ none :: js.map some := by
    rintro (_|j)
    · exact .head _
    exact .tail _ (List.mem_map_of_mem some (cj j))
  rw [directed,beq_iff_eq,certificate105 _ _ _ _ _ _ _ _ h _ _ ci full]
  constructor
  · rintro ⟨r,⟨k,c,all,w⟩,rest⟩
    exact ⟨r,⟨k,c,fun j => all (some j),w⟩,of_decide_eq_true (all none),rest⟩
  rintro ⟨r,⟨k,c,all,w⟩,eq,rest⟩
  refine ⟨r,⟨k,c,?_,w⟩,rest⟩
  rintro (_|j)
  · exact decide_eq_true eq
  exact all j

def differs (c : C) (x y : Setoff.Result P) :=
  match view x c, view y c with
  | .ok v, .ok w => decide (v ≠ w)
  | _, _ => false

def inquiry (db : Journal String P) (log : List (Notice String)) (vs : I → Input P)
    (edge : I → I → Bool) (rules : J → Constraint) (ids : List I) (js : List J)
    (e : Edge) (c : C) :=
  let run := directed b ns seen db log vs edge rules ids js
  run e fun x => run (e.2,e.1) (differs view c x)

theorem inquiry105 (h : filed ds policy vs) (ids : List I) (js : List J)
    (ci : ∀ i, i ∈ ids) (cj : ∀ j, j ∈ js) (e : Edge) (c : C) :
    inquiry view b ns seen a.journal rows vs edge rules ids js e c = true ↔
      ∃ r, F r ∧ r e = true ∧ ∃ x, Certified b ns seen r x ∧
      ∃ u, F u ∧ u (e.2,e.1) = true ∧ ∃ y, Certified b ns seen u y ∧
      ∃ v w, view x c = .ok v ∧ view y c = .ok w ∧ v ≠ w := by
  have eq (x y : Setoff.Result P) : differs view c x y = true ↔
      ∃ v w, view x c = .ok v ∧ view y c = .ok w ∧ v ≠ w := by
    cases l : view x c <;> cases k : view y c <;> simp [differs,l,k]
  simp only [inquiry,directed105 _ _ _ _ _ _ _ _ h ids js ci cj,eq]


def witnesses (cs : List C) (db : Journal String P) (log : List (Notice String)) (vs : I → Input P)
    (edge : I → I → Bool) (rules : J → Constraint) (ids : List I) (js : List J) :=
  match noticeStages b ns seen with
  | .error _ => []
  | .ok xs =>
    let ys := byDecision xs
    ys.bind fun i => ys.bind fun j =>
      if i.notice.id ≠ j.notice.id ∧ i.decision = j.decision then
        (cs.filter (inquiry view b ns seen db log vs edge rules ids js (event i,event j))).map
          (fun c => (i.notice.id,j.notice.id,i.decision,i.effective,j.effective,c))
      else []

theorem witnesses105 (h : filed ds policy vs) (ids : List I) (js : List J)
    (ci : ∀ i, i ∈ ids) (cj : ∀ j, j ∈ js) (cs : List C) :
    (∃ w, w ∈ witnesses view b ns seen cs a.journal rows vs edge rules ids js) ↔
      conflict cs view b ns seen ds policy vs edge rules := by
  constructor
  · rintro ⟨w,m⟩
    unfold witnesses at m
    split at m
    · contradiction
    obtain ⟨i,_,mi⟩ := (Composition.member_bind ..).mp m
    obtain ⟨j,_,mj⟩ := (Composition.member_bind ..).mp mi
    split at mj
    · obtain ⟨c,k,_⟩ := List.mem_map.mp mj
      obtain ⟨mem,pass⟩ := List.mem_filter.mp k
      obtain ⟨r,l,_,x,p,u,t,_,y,q,d⟩ := (inquiry105 view b ns seen ds policy vs edge rules
        h ids js ci cj _ _).mp pass
      exact ⟨r,u,l,t,x,y,p,q,c,mem,d⟩
    contradiction
  intro err
  obtain ⟨r,u,l,t,⟨xs,read,i,mi,j,mj,_,_,ne,time,left,right⟩,x,y,p,q,c,mem,d⟩ :=
    dispute b ns seen cs view ds policy vs edge rules err
  simp only [witnesses,read]
  refine ⟨(i.notice.id,j.notice.id,i.decision,i.effective,j.effective,c),
    (Composition.member_bind ..).mpr ⟨i,mi,(Composition.member_bind ..).mpr ⟨j,mj,?_⟩⟩⟩
  rw [if_pos ⟨ne,time⟩]
  refine List.mem_map.mpr ⟨c,List.mem_filter.mpr ⟨mem,?_⟩,rfl⟩
  exact (inquiry105 view b ns seen ds policy vs edge rules h ids js ci cj _ _).mpr
    ⟨r,l,left,x,p,u,t,right,y,q,d⟩

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
