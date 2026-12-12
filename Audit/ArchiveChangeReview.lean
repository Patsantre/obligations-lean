import Audit.ArchivePeriods
import Audit.ArchiveReview

namespace Obligations.Audit.ArchiveChangeReview
open ArchiveCalendar ArchiveChanges ArchivePeriods ArchiveInputs CourtAwardParagraphs
open CourtArchiveRealization
open ArchiveReview (accepted accepted_iff statement)
variable {K P : Type} [DecidableEq K] [DecidableEq P]
variable (s : Source K P) (es : List (Entry K P)) (ts : List Detail)

abbrev Member (ts : List Detail) := {t // t ∈ ts}
def dates (t : Member ts) := t.val.toObservation
def claims (t : Member ts) := statement t.val
def valid := s.file.penalty.isNone && chain s es &&
  ts.all fun t => check (view s es t.toObservation) t.toObservation

theorem valid_iff : valid s es ts = true ↔ Ready s es (dates ts) := by
  simp only [valid,Ready,Bool.and_eq_true,List.all_eq_true,check_iff]
  have e : s.file.penalty.isNone = true ↔ s.file.penalty = none := by
    cases s.file.penalty <;> simp
  rw [e,and_assoc]
  exact ⟨fun h => ⟨h.1,h.2.1,fun t => h.2.2 t.val t.property⟩,
    fun h => ⟨h.1,h.2.1,fun t m => h.2.2 ⟨t,m⟩⟩⟩

def rows (k : Option K) := ts.filter fun t => decide (key es t.known = k)
def options (k : Option K) := accepted (source s es k) (rows es ts k)
def possible := ts.all fun t => !(options s es ts (key es t.known)).isEmpty

theorem member (t : Detail) (k : Option K) :
    t ∈ rows es ts k ↔ t ∈ ts ∧ key es t.known = k := by
  simp [rows,List.mem_filter]

theorem good (ok : Ready s es (dates ts)) (k : Option K) :
    ArchiveReview.Good (source s es k) (rows es ts k) := by
  intro t m
  obtain ⟨h,rfl⟩ := (member ..).mp m
  rw [resolve s es ok.2.1 t.toObservation]
  exact (check_iff ..).mpr (ok.2.2 ⟨t,h⟩)

def chosen (k : Option K) := canonical (source s es k) (options s es ts k).head?

theorem sound (ok : Ready s es (dates ts)) (pass : possible s es ts = true) :
    Realizes s es (dates ts) (chosen s es ts) ∧
    ∀ t ∈ ts, let x := chosen s es ts (key es t.known)
              statement t x.choice (x.balances t.cut t.known) := by
  have one (t : Detail) (m : t ∈ ts) :
      let x := chosen s es ts (key es t.known)
      AtDate (view s es t.toObservation) t.toObservation x ∧
        statement t x.choice (x.balances t.cut t.known) := by
    have test := List.all_eq_true.mp pass t m
    let k := key es t.known
    obtain ⟨n,ns,e⟩ : ∃ n ns, options s es ts k = n :: ns := by
      cases h : options s es ts k with
      | nil =>
        change (! (options s es ts k).isEmpty) = true at test
        rw [h] at test
        contradiction
      | cons n ns => exact ⟨n,ns,rfl⟩
    have mem : n ∈ options s es ts k := by rw [e]; exact .head _
    obtain ⟨o,choice,_,all⟩ := (accepted_iff _ _ (good s es ts ok k) n).mp mem
    obtain ⟨w,h⟩ := all t ((member ..).mpr ⟨m,rfl⟩)
    have v := (check_iff ..).mp (good s es ts ok k t ((member ..).mpr ⟨m,rfl⟩))
    have same : chosen s es ts k = canonical (source s es k) o.choice := by
      rw [chosen,e,choice]; rfl
    change AtDate _ _ (chosen s es ts k) ∧ statement t _ _
    rw [determined _ _ v _ w] at h
    rw [same,← resolve s es ok.2.1 t.toObservation]
    exact ⟨normalize _ _ v o w,h⟩
  exact ⟨fun t => (one t.val t.property).1,fun t m => (one t m).2⟩

theorem exact (ok : Ready s es (dates ts)) :
    possible s es ts = true ↔ Joint s es (dates ts) (claims ts) := by
  constructor
  · intro pass
    obtain ⟨w,h⟩ := sound _ _ _ ok pass
    exact ⟨_,w,fun t => h t.val t.property⟩
  · rintro ⟨o,w,h⟩
    apply List.all_eq_true.mpr
    intro t m
    let k := key es t.known
    have a := (w ⟨t,m⟩).1
    have numeric : ∃ n, (o k).choice = some n := by
      have z := h ⟨t,m⟩
      change statement t (o k).choice ((o k).balances t.cut t.known) at z
      obtain ⟨p,d,e,_⟩ := z
      cases eq : (o k).choice with
      | some n => exact ⟨n,rfl⟩
      | none =>
        have v := determined _ _ (ok.2.2 ⟨t,m⟩) _ (w ⟨t,m⟩)
        change (o k).balances t.cut t.known = (canonical _ (o k).choice).balances t.cut t.known at v
        rw [eq,e] at v
        contradiction
    obtain ⟨n,eq⟩ := numeric
    have mem : n ∈ options s es ts k := by
      apply (accepted_iff _ _ (good _ _ _ ok k) n).mpr
      refine ⟨o k,eq,a,?_⟩
      intro u mu
      obtain ⟨um,e⟩ := (member ..).mp mu
      rw [← e,resolve s es ok.2.1 u.toObservation]
      exact ⟨w ⟨u,um⟩,h ⟨u,um⟩⟩
    change (!(options s es ts k).isEmpty) = true
    cases e : options s es ts k with
    | nil => rw [e] at mem; contradiction
    | cons => rfl

inductive Result where
  | invalid
  | unresolved
  | conflict
  | consistent
  deriving DecidableEq

def audit :=
  if valid s es ts then
    if courtRange s.hearing = .openMinimum then Result.unresolved
    else if possible s es ts then .consistent else .conflict
  else .invalid

theorem invalid_iff : audit s es ts = .invalid ↔ ¬Ready s es (dates ts) := by
  rw [← valid_iff,audit]
  cases valid s es ts <;> cases courtRange s.hearing <;> cases possible s es ts <;> simp

theorem unresolved_iff : audit s es ts = .unresolved ↔
    Ready s es (dates ts) ∧ (courtRange s.hearing).admits none := by
  rw [← valid_iff,audit]
  cases valid s es ts <;> cases courtRange s.hearing <;> cases possible s es ts <;>
    simp [CourtAwardRange.Awards.admits]

theorem consistent_iff : audit s es ts = .consistent ↔
    Ready s es (dates ts) ∧ courtRange s.hearing ≠ .openMinimum ∧
    Joint s es (dates ts) (claims ts) := by
  rw [audit]
  split
  · rename_i h
    have ok := (valid_iff ..).mp h
    rw [← exact _ _ _ ok]
    split <;> (try split) <;> simp_all
  · rename_i h
    simp [← valid_iff,h]

theorem conflict_iff : audit s es ts = .conflict ↔
    Ready s es (dates ts) ∧ courtRange s.hearing ≠ .openMinimum ∧
    ¬Joint s es (dates ts) (claims ts) := by
  rw [audit]
  split
  · rename_i h
    have ok := (valid_iff ..).mp h
    rw [← exact _ _ _ ok]
    split <;> (try split) <;> simp_all
  · rename_i h
    simp [← valid_iff,h]

end Obligations.Audit.ArchiveChangeReview
