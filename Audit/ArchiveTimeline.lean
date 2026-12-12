import Audit.ArchiveRevisions
import Audit.ArchiveStatements

namespace Obligations.Audit.ArchiveTimeline
open ArchiveCalendar ArchiveInputs ArchiveRevisions ArchiveDecision ArchiveStatements
open CourtArchiveRealization CourtAwardParagraphs
variable {K P T : Type} [DecidableEq K] [DecidableEq P]
variable (s : Source K P) (rs : List (Act K P))

abbrev Timeline (K : Type) := Option K → Outcome

def build (n : Option Nat) (id : Option K) : Outcome :=
  let v := install s (version rs id)
  match id with
  | none => canonical v n
  | some _ => history v

def snapshot (n : Option Nat) (d : Observation) : Outcome :=
  match active d.known rs with
  | none => canonical (archive s rs d) n
  | some _ => history (archive s rs d)

theorem project (ok : chain s rs = true) (n : Option Nat) (d : Observation) :
    build s rs n (key d.known rs) = snapshot s rs n d := by
  unfold build
  rw [resolve s rs ok]
  unfold snapshot archive key
  cases active d.known rs <;> rfl

theorem snapshot_valid (d : Observation) (valid : Valid (archive s rs d) d)
    (n : Option Nat) (allowed : (courtRange s.hearing).admits n) :
    AtDate (archive s rs d) d (snapshot s rs n d) := by
  unfold snapshot
  cases e : active d.known rs with
  | some r => exact all_dates _ _ ((check_iff ..).mpr valid)
  | none =>
    apply (single _ _ valid n).mpr
    exact ⟨allowed,fun r h => by simp [archive,install,e,Observation.fromFile,Option.filter] at h⟩

theorem stable (n : Option Nat) (d : Observation) (r : Act K P)
    (late : d.known.before r.doc.known = true) :
    snapshot s (r::rs) n d = snapshot s rs n d := by
  simp [snapshot,archive,active,ArchiveRevisions.visible,List.filter,late]

variable (dates : T → Observation)

def Ready := s.file.penalty = none ∧ chain s rs = true ∧
  ∀ t, Valid (archive s rs (dates t)) (dates t)

def Realizes (o : Timeline K) :=
  (courtRange s.hearing).admits (o none).choice ∧ ∀ t,
    AtDate (archive s rs (dates t)) (dates t) (o (key (dates t).known rs))

theorem simultaneous (ok : Ready s rs dates) (n : Option Nat)
    (allowed : (courtRange s.hearing).admits n) : Realizes s rs dates (build s rs n) := by
  refine ⟨allowed,fun t => ?_⟩
  rw [project s rs ok.2.1]
  exact snapshot_valid _ _ _ (ok.2.2 t) _ allowed

theorem exists_timeline (ok : Ready s rs dates) : ∃ o, Realizes s rs dates o :=
  ⟨_,simultaneous _ _ _ ok _ (initial_ok s)⟩

theorem certifies (ok : Ready s rs dates) (t : T) : checked s rs (dates t) = true := by
  simp [checked,ok.1,past s rs _ ok.2.1,(check_iff ..).mpr (ok.2.2 t)]

theorem observable (ok : Ready s rs dates) (o : Timeline K) (w : Realizes s rs dates o) (t : T) :
    let d := dates t
    let x := o (key d.known rs)
    let y := snapshot s rs (o none).choice d
    x.choice = y.choice ∧ x.balances d.cut d.known = y.balances d.cut d.known := by
  let d := dates t
  let x := o (key d.known rs)
  have f : AtDate (archive s rs d) d x := w.2 t
  have bal := determined _ _ (ok.2.2 t) _ f
  change x.choice = (snapshot s rs (o none).choice d).choice ∧
    x.balances d.cut d.known = (snapshot s rs (o none).choice d).balances d.cut d.known
  unfold snapshot
  cases e : active d.known rs with
  | none =>
    have eq : x = o none := by simp [x,key,e]
    exact ⟨by rw [eq]; rfl,by rw [bal,eq]⟩
  | some r =>
    have seen := document_at s rs d r e
    have eq := ((f.2 d (.head _)).2.2.1 r.doc seen).trans
      (binding _ _ (ok.2.2 t) r.doc seen).symm
    exact ⟨eq,by rw [bal,eq]; rfl⟩

variable (claims : T → Claim)

def Joint := ∃ o, Realizes s rs dates o ∧ ∀ t,
  let d := dates t
  let x := o (key d.known rs)
  claims t x.choice (x.balances d.cut d.known)

def Agrees (n : Option Nat) (t : T) :=
  let d := dates t
  let x := snapshot s rs n d
  claims t x.choice (x.balances d.cut d.known)

theorem exact (ok : Ready s rs dates) :
    Joint s rs dates claims ↔ ∃ n ∈ choices (courtRange s.hearing), ∀ t, Agrees s rs dates claims n t := by
  constructor
  · rintro ⟨o,w,h⟩
    refine ⟨(o none).choice,(covers ..).mpr w.1,fun t => ?_⟩
    obtain ⟨a,b⟩ := observable _ _ _ ok o w t
    have v := h t
    dsimp only at v
    rw [a,b] at v
    exact v
  · rintro ⟨n,m,h⟩
    refine ⟨_,simultaneous _ _ _ ok _ ((covers ..).mp m),fun t => ?_⟩
    dsimp only
    rw [project s rs ok.2.1]
    exact h t

end Obligations.Audit.ArchiveTimeline
