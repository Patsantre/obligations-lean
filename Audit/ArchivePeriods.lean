import Audit.ArchiveChanges
import Audit.ArchiveStatements

namespace Obligations.Audit.ArchivePeriods
open ArchiveCalendar ArchiveChanges ArchiveDecision ArchiveInputs CourtAwardParagraphs
open CourtArchiveRealization ArchiveStatements
variable {K P T : Type} [DecidableEq K] [DecidableEq P]
variable (s : Source K P) (es : List (Entry K P)) (dates : T → Observation)

def Ready := s.file.penalty = none ∧ chain s es = true ∧
  ∀ t, Valid (view s es (dates t)) (dates t)

def Realizes (o : Option K → Outcome) :=
  ∀ t, AtDate (view s es (dates t)) (dates t) (o (key es (dates t).known))

theorem simultaneous (ok : Ready s es dates) :
    Realizes s es dates (fun k => history (source s es k)) := by
  intro t
  dsimp only
  rw [resolve s es ok.2.1]
  exact all_dates _ _ ((check_iff ..).mpr (ok.2.2 t))

theorem pinned (ok : Ready s es dates) (o : Option K → Outcome)
    (w : Realizes s es dates o) (t : T) (e : Entry K P) (r : Damages.PenaltyAward K P)
    (act : active (dates t).known es = some e) (doc : e.doc = some r) :
    (o (some e.id)).choice = some r.decision.awarded ∧
      (o (some e.id)).balances (dates t).cut (dates t).known =
        (history (view s es (dates t))).balances (dates t).cut (dates t).known := by
  have whenKnown : e.known = r.known := by
    cases e with
    | mk id prev change =>
      cases change <;> simp [Entry.doc] at doc <;> subst r <;> rfl
  have seen := (picked _ _ _ act).2
  rw [whenKnown] at seen
  have read : ((dates t).fromFile (view s es (dates t)).file).file.penalty = some r := by
    simp [view,install,act,doc,Observation.fromFile,Option.filter,seen]
  have h := w t
  simp only [key,act,Option.map] at h
  have eq := (h.2 _ (.head _)).2.2.1 r read
  refine ⟨eq,?_⟩
  rw [determined _ _ (ok.2.2 t) _ h,eq,← binding _ _ (ok.2.2 t) r read]
  rfl

theorem free_period (ok : Ready s es dates) (k : Option K)
    (empty : (source s es k).file.penalty = none) (n : Option Nat) :
    (courtRange s.hearing).admits n →
    ∃ o, Realizes s es dates o ∧ (o k).choice = n := by
  intro allowed
  let o := fun j => if j = k then canonical (source s es k) n else history (source s es j)
  refine ⟨o,?_,by simp [o,canonical]⟩
  intro t
  dsimp only [o]
  split
  · rename_i e
    rw [← e,resolve s es ok.2.1] at empty ⊢
    exact (ArchiveCalendar.single _ _ (ok.2.2 t) _).mpr
      ⟨allowed,fun r h => by simp [Observation.fromFile,empty,Option.filter] at h⟩
  · exact ArchivePeriods.simultaneous s es dates ok t

variable (claims : T → Claim)

def Joint := ∃ o, Realizes s es dates o ∧ ∀ t,
  let d := dates t
  let x := o (key es d.known)
  claims t x.choice (x.balances d.cut d.known)

def SubsetAt (k : Option K) := {t // key es (dates t).known = k}

def Local (k : Option K) := ArchiveStatements.Joint (source s es k)
  (fun t : SubsetAt es dates k => dates t.val) (fun t => claims t.val)

theorem split_iff (ok : Ready s es dates) :
    Joint s es dates claims ↔ ∀ k, Local s es dates claims k := by
  constructor
  · rintro ⟨o,w,h⟩ k
    by_cases occurs : ∃ t, key es (dates t).known = k
    · obtain ⟨t,eq⟩ := occurs
      have a := (w t).1
      rw [eq] at a
      refine ⟨o k,a,?_⟩
      rintro ⟨u,rfl⟩
      exact ⟨by rw [resolve s es ok.2.1]; exact w u,h u⟩
    · refine ⟨history (source s es k),allowed _,?_⟩
      exact fun t => False.elim (occurs ⟨t.val,t.property⟩)
  · intro each
    let o := fun k => (each k).choose
    have one (t : T) := (each (key es (dates t).known)).choose_spec.2 ⟨t,rfl⟩
    refine ⟨o,?_,fun t => (one t).2⟩
    intro t
    rw [← resolve s es ok.2.1]
    exact (one t).1

theorem finite_test (ok : Ready s es dates) :
    Joint s es dates claims ↔ ∀ k, ∀ xs : List (SubsetAt es dates k),
      xs.length ≤ (choices (courtRange s.hearing)).length →
      Compatible (source s es k) (fun t : SubsetAt es dates k => dates t.val)
        (fun t => claims t.val) xs := by
  rw [split_iff _ _ _ _ ok]
  apply forall_congr'
  intro k
  apply ArchiveStatements.finite_test
  rintro ⟨t,rfl⟩
  rw [resolve s es ok.2.1]
  exact ok.2.2 t

end Obligations.Audit.ArchivePeriods
