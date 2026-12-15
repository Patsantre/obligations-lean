import Audit.BookSetoffIntakeCatalog
namespace Obligations.Audit.BookSetoffIntake
open BookFill BookFill.Intake BookReadings AssignedSetoff
open Surety (Moment)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
variable {P B T : Type} [DecidableEq P] [DecidableEq B] [DecidableEq T]

variable {I K : Type}
variable (zs : I → Desk.Form P B) (held : I → Bool) (key : I → K)
  (files : I → Evidence P T)

def archive :=
  ∃ (ws : I → Desk.World P B sarbash) (k : Desk.Register) (index : K → Option (AssignedSetoff.Result P)),
    Desk.faithful ws k ∧ faithful zs key index ∧
    ∀ i, (ws i).inputForm = zs i ∧ (ws i).held = held i ∧ supported (ws i).packet.fin (files i)

theorem final_same (w : Desk.World P B sarbash) : w.packet.fin = w.inputForm.fin :=
  congrArg (fun z : Desk.Form P B => z.fin) w.original.1

theorem world105 : solution zs held key files ↔ archive zs held key files := by
  constructor
  · rintro ⟨ok,good,index,h⟩
    obtain ⟨rows,done,pairs⟩ := (Desk.criterion _ _ _).mp ok
    have build (i) : ∃ w : Desk.World P B sarbash, w.inputForm = zs i ∧
        w.held = held i ∧ w.facts = rows i := by
      obtain ⟨p,⟨link,v,s,m⟩,eq⟩ := (Desk.summary_exact _ _ _ _).mp (done i)
      exact ⟨⟨zs i,held i,p,v,s,link,m⟩,rfl,rfl,eq⟩
    let ws := fun i => (build i).choose
    have props (i) : (ws i).inputForm = zs i ∧ (ws i).held = held i ∧
        (ws i).facts = rows i := (build i).choose_spec
    have joint : Desk.World.jointly ws := by
      apply (Desk.World.exact _).mpr
      intro i j
      rw [(props i).2.2,(props j).2.2]
      exact pairs i j
    obtain ⟨k,hk⟩ := (Desk.faithful_exact ws).mp joint
    refine ⟨ws,k,index,hk,h,fun i => ⟨(props i).1,(props i).2.1,?_⟩⟩
    rw [final_same,(props i).1]
    exact good i
  rintro ⟨ws,k,index,hk,h,all⟩
  refine ⟨(Desk.criterion _ _ _).mpr ⟨fun i => (ws i).facts,?_,
    (Desk.World.exact ws).mp ((Desk.faithful_exact ws).mpr ⟨k,hk⟩)⟩,?_,index,h⟩
  · intro i
    dsimp only
    rw [← (all i).1,← (all i).2.1]
    exact (ws i).computed
  intro i
  rw [← (all i).1,← final_same]
  exact (all i).2.2

theorem rows105 (ok : solution zs held key files) (i : I) :
    let z := zs i
    (∃ x, finalSolved z.fin z.terms sarbash x) ∧
    ∀ x, finalSolved z.fin z.terms sarbash x → linked z.fin x := by
  obtain ⟨ws,_,_,_,_,all⟩ := (world105 _ _ _ _).mp ok
  have m := (ws i).matchesSource
  have mode : (ws i).packet.q.reading = sarbash := by rw [← m.court]; exact (ws i).source.reading
  obtain ⟨_,_,_,_,_,_,_,_,_,_,fin⟩ := m.input
  rw [mode,final_same,(all i).1] at fin
  exact linked_all _ _ _ fin (ok.2.1 i)
end Obligations.Audit.BookSetoffIntake
