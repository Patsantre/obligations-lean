import Audit.TransferSharesLinks

namespace Obligations.Audit.TransferSharesJoint
open ClaimTransfer Priority TransferPriority TransferRun TransferReplay TransferDelta
open TransferShares
open TransferContinuation (Plan Result chain)
open Surety (Moment)
open Consistency Composition
variable {P : Type} [DecidableEq P]

structure Request (P : Type) where
  src : Case P
  seen : Moment
  stop : Moment
  plan : Plan P
  choice : Allocation
  defence : P → SeveralDebtors.ClaimFacts
  event : P → SeveralDebtors.PersonalEvent

def prepare (q : Request P) (b : Answer P) : History P :=
  ⟨q.src,q.seen,q.stop,q.plan,q.choice,b,q.defence,q.event⟩

def atEnd (h : History P) : Assessment (History P) Unit := ⟨h,h.stop,h.seen,()⟩

def certified (h : History P) (o : Output P) :=
  accepted h ∧ Witness (model P h.stop) (atEnd h) o

theorem certificate (h : History P) :
    (∃ o, certified h o) ↔ accepted h ∧ check h = true := by
  constructor
  · rintro ⟨o,acc,w⟩
    rw [model,DatedRegistry.exact,ParagraphSources.Applications.dated_iff] at w
    exact ⟨acc,(check_iff h).mpr (fun v m => ⟨o.assessment v,(w.1.2.2 v m).1⟩)⟩
  rintro ⟨acc,good⟩
  exact ⟨result h,acc,realize h.stop (atEnd h) ⟨rfl,rfl,rfl,acc⟩ good⟩

theorem unique (h : History P) (o u : Output P) (x : certified h o) (y : certified h u) :
    o.demand = u.demand ∧ ∀ v ∈ rows h, o.assessment v = u.assessment v := by
  obtain ⟨_,xw⟩ := x
  obtain ⟨_,yw⟩ := y
  rw [model,DatedRegistry.exact,ParagraphSources.Applications.dated_iff] at xw yw
  refine ⟨xw.1.2.1.trans yw.1.2.1.symm,?_⟩
  intro v m
  exact Option.some.inj (Except.ok.inj
    ((xw.1.2.2 v m).1.symm.trans (yw.1.2.2 v m).1))

structure Verdict (P : Type) where
  book : Answer P
  risks : List (String × Risk String P)
  demand : P → FormationClaims.Question P → Prop

inductive Failure where
  | accounting (e : TransferShares.Gap)
  | incomplete (ids : List String)
  deriving DecidableEq

def project (h : History P) (o : Output P) : Verdict P :=
  ⟨h.book,(rows h).map (fun v => (v.id,o.assessment v)),o.demand⟩

def evaluate (q : Request P) : Except Failure (Verdict P) :=
  match assess q.src q.seen q.choice q.stop q.plan with
  | .error e => .error (.accounting e)
  | .ok b =>
    let h := prepare q b
    if check h then .ok (project h (result h))
    else .error (.incomplete (((rows h).filter (fun v =>
      !((risk h v).toOption.join).isSome)).map Entry.id))

theorem exact (q : Request P) (v : Verdict P) :
    evaluate q = .ok v ↔ ∃ b o, certified (prepare q b) o ∧ project (prepare q b) o = v := by
  unfold evaluate
  constructor
  · intro ok
    split at ok <;> try contradiction
    rename_i b old
    dsimp only at ok
    split at ok <;> try contradiction
    rename_i good
    exact ⟨b,_,⟨old,realize q.stop (atEnd (prepare q b)) ⟨rfl,rfl,rfl,old⟩ good⟩,Except.ok.inj ok⟩
  rintro ⟨b,o,w,rfl⟩
  let h := prepare q b
  have old : assess q.src q.seen q.choice q.stop q.plan = .ok b := w.1
  have good := ((certificate h).mp ⟨o,w⟩).2
  have z : certified h (result h) := ⟨old,realize h.stop (atEnd h) ⟨rfl,rfl,rfl,old⟩ good⟩
  obtain ⟨d,r⟩ := unique h _ _ z w
  rw [old]
  change (if check h then _ else _) = _
  rw [if_pos good]
  have agree (vs : List (Wire P)) (sub : ∀ v ∈ vs, v ∈ rows h) :
      vs.map (fun v => (v.id,(result h).assessment v)) =
      vs.map (fun v => (v.id,o.assessment v)) := by
    induction vs with
    | nil => rfl
    | cons v vs ih =>
      rw [List.map,List.map,r v (sub v (.head _)),ih (fun u m => sub u (.tail _ m))]
  unfold project
  rw [d,agree _ (fun _ m => m)]

end Obligations.Audit.TransferSharesJoint
