import Audit.DatedApplications

namespace Obligations.Audit.ParagraphSources.Applications
open Consistency Composition
open Surety (Moment)

variable {I J H R O V : Type} (l : Applications I H R O) (r : Applications J H R V)
  (ld : I → Moment) (rd : J → Moment)
  (domain : Assessment H R → Prop) (left : Assessment H R → O → Prop)
  (right : Assessment H R → V → Prop) (agree : Assessment H R → O → V → Prop)

def project {W X : Type} (p : Family.Part H R W) (read : X → W) : Family.Part H R X :=
  ⟨p.History,p.Reading,p.Rule,p.Claim,p.Finding,p.Outcome,p.localModel,p.inputs,
    fun x => p.outcome (read x),p.applies⟩

def either {X : Type _} (x : I → X) (y : J → X) : I ⊕ J → X
  | .inl i => x i
  | .inr j => y j

def join : Applications (I ⊕ J) H R (O × V) where
  number := either l.number r.number
  part := either (fun i => project (l.part i) Prod.fst) (fun j => project (r.part j) Prod.snd)
  registered := by
    intro k
    cases k with
    | inl i => exact l.registered i
    | inr j => exact r.registered j

def joined := (l.join r).dated (either ld rd) domain
  (fun a out => left a out.1 ∧ right a out.2 ∧ agree a out.1 out.2)

theorem joined_domain (a : Assessment H R) :
    (l.joined r ld rd domain left right agree).admissible a ↔
      (l.dated ld domain left).admissible a ∧ (r.dated rd domain right).admissible a := by
  constructor
  · rintro ⟨ok,all⟩
    exact ⟨⟨ok,fun i => all (.inl i)⟩,⟨ok,fun j => all (.inr j)⟩⟩
  · rintro ⟨⟨ok,x⟩,_,y⟩
    refine ⟨ok,?_⟩
    intro k
    cases k with
    | inl i => exact x i
    | inr j => exact y j

theorem joined_iff (a : Assessment H R) (out : O × V) :
    Witness (l.joined r ld rd domain left right agree) a out ↔
      Witness (l.dated ld domain left) a out.1 ∧
      Witness (r.dated rd domain right) a out.2 ∧ agree a out.1 out.2 := by
  unfold joined
  rw [dated_iff,dated_iff,dated_iff]
  constructor
  · rintro ⟨⟨x,y,both⟩,all⟩
    exact ⟨⟨x,fun i => all (.inl i)⟩,⟨y,fun j => all (.inr j)⟩,both⟩
  · rintro ⟨⟨x,xw⟩,⟨y,yw⟩,both⟩
    refine ⟨⟨x,y,both⟩,?_⟩
    intro k
    cases k with
    | inl i => exact xw i
    | inr j => exact yw j

theorem extend_iff (a : Assessment H R) (x : O)
    (extend : Witness (l.dated ld domain left) a x →
      ∃ y, Witness (r.dated rd domain right) a y ∧ agree a x y) :
    (∃ y, Witness (l.joined r ld rd domain left right agree) a (x,y)) ↔
      Witness (l.dated ld domain left) a x := by
  constructor
  · rintro ⟨y,w⟩
    exact ((joined_iff ..).mp w).1
  · intro w
    obtain ⟨y,rw,ok⟩ := extend w
    exact ⟨y,(joined_iff ..).mpr ⟨w,rw,ok⟩⟩

end Obligations.Audit.ParagraphSources.Applications
