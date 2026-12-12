import Audit.ArchiveTimeline
import Audit.ArchiveReview

namespace Obligations.Audit.ArchiveRevisionReview
open ArchiveCalendar ArchiveInputs ArchiveRevisions ArchiveDecision ArchiveTimeline
open ArchiveStatements (choices covers)
open ArchiveReview (statement agrees agrees_iff)
open CourtArchiveRealization CourtAwardParagraphs
variable {K P : Type} [DecidableEq K] [DecidableEq P]
variable (s : Source K P) (rs : List (Act K P)) (ts : List Detail)

abbrev Member (ts : List Detail) := {t // t ∈ ts}
def dates (t : Member ts) := t.val.toObservation
def claims (t : Member ts) := statement t.val

def valid := s.file.penalty.isNone && chain s rs &&
  ts.all fun t => check (archive s rs t.toObservation) t.toObservation

theorem valid_iff : valid s rs ts = true ↔ Ready s rs (dates ts) := by
  simp only [valid,Ready,Bool.and_eq_true,List.all_eq_true,check_iff]
  have e : s.file.penalty.isNone = true ↔ s.file.penalty = none := by
    cases s.file.penalty <;> simp
  rw [e,and_assoc]
  exact ⟨fun h => ⟨h.1,h.2.1,fun t => h.2.2 t.val t.property⟩,
    fun h => ⟨h.1,h.2.1,fun t m => h.2.2 ⟨t,m⟩⟩⟩

def test (n : Option Nat) (t : Detail) :=
  let v := archive s rs t.toObservation
  match (snapshot s rs n t.toObservation).choice with
  | none => false
  | some k => agrees v k t

theorem test_iff (n : Option Nat) (t : Detail) :
    test s rs n t = true ↔
      let x := snapshot s rs n t.toObservation
      statement t x.choice (x.balances t.cut t.known) := by
  have eq : snapshot s rs n t.toObservation = canonical (archive s rs t.toObservation)
      (snapshot s rs n t.toObservation).choice := by
    unfold snapshot
    split <;> rfl
  unfold test
  dsimp only
  generalize snapshot s rs n t.toObservation = x at eq ⊢
  cases h : x.choice with
  | none =>
    rw [h] at eq
    rw [eq]
    simp [statement,ArchiveStatements.amountsDue,canonical]
  | some k =>
    rw [h] at eq
    rw [eq]
    exact agrees_iff _ _ _

def matchesAll (n : Option Nat) := ts.all (test s rs n)

theorem matches_iff (n : Option Nat) : matchesAll s rs ts n = true ↔
    ∀ t, Agrees s rs (dates ts) (claims ts) n t := by
  rw [matchesAll,List.all_eq_true]
  exact ⟨fun h t => (test_iff _ _ _ _).mp (h t.val t.property),
    fun h t m => (test_iff _ _ _ _).mpr (h ⟨t,m⟩)⟩

/-- Если все срезы относятся к известным актам, начальный пример
не влияет на расчёт. -/
def pinned := ts.all fun t => (active t.known rs).isSome

def pool := if pinned rs ts then [initial (courtRange s.hearing)]
  else choices (courtRange s.hearing)

theorem insensitive (h : pinned rs ts = true) (n m : Option Nat)
    (ok : matchesAll s rs ts n = true) : matchesAll s rs ts m = true := by
  apply List.all_eq_true.mpr
  intro t k
  have w := List.all_eq_true.mp ok t k
  obtain ⟨r,e⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp h t k)
  simpa only [test,snapshot,e] using w

def answers := (pool s rs ts).filter (matchesAll s rs ts)

theorem answers_iff (ok : Ready s rs (dates ts)) :
    (∃ n, n ∈ answers s rs ts) ↔ Joint s rs (dates ts) (claims ts) := by
  rw [ArchiveTimeline.exact _ _ _ _ ok]
  simp only [answers,List.mem_filter,matches_iff]
  unfold pool
  split
  · rename_i h
    constructor
    · rintro ⟨n,m,u⟩
      simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      subst n
      exact ⟨_,(covers ..).mpr (initial_ok s),u⟩
    · rintro ⟨n,_,u⟩
      exact ⟨_,.head _,(matches_iff ..).mp (insensitive s rs ts h n _
        ((matches_iff ..).mpr u))⟩
  · exact Iff.rfl

inductive Result where
  | invalid
  | unresolved
  | conflict
  | consistent (initialChoice : Option Nat)
  deriving DecidableEq

def audit : Result :=
  if valid s rs ts then
    if courtRange s.hearing = .openMinimum then .unresolved
    else match answers s rs ts with
      | [] => .conflict
      | n :: _ => .consistent n
  else .invalid

theorem consistent (n : Option Nat) (ok : audit s rs ts = .consistent n) :
    Ready s rs (dates ts) ∧ Realizes s rs (dates ts) (build s rs n) ∧
    ∀ t : Member ts,
      let d := dates ts t
      let x := build s rs n (key d.known rs)
      claims ts t x.choice (x.balances d.cut d.known) := by
  unfold audit at ok
  split at ok
  · rename_i v
    have ready := (valid_iff ..).mp v
    split at ok
    · contradiction
    split at ok
    · contradiction
    rename_i k ks e
    cases ok
    have mem : n ∈ answers s rs ts := by rw [e]; exact .head _
    obtain ⟨m,h⟩ := List.mem_filter.mp mem
    have allowed : (courtRange s.hearing).admits n := by
      unfold pool at m
      split at m
      · simp at m
        subst n
        exact initial_ok s
      · exact (covers ..).mp m
    refine ⟨ready,ArchiveTimeline.simultaneous _ _ _ ready n allowed,?_⟩
    intro t
    dsimp only
    rw [project s rs ready.2.1]
    exact (matches_iff ..).mp h t
  · contradiction

theorem conflict_iff : audit s rs ts = .conflict ↔
    Ready s rs (dates ts) ∧ courtRange s.hearing ≠ .openMinimum ∧
      ¬ Joint s rs (dates ts) (claims ts) := by
  unfold audit
  split
  · rename_i v
    have ready := (valid_iff ..).mp v
    rw [← answers_iff _ _ _ ready]
    split <;> cases answers s rs ts <;> simp_all
    exact ⟨_,fun h => False.elim (h rfl)⟩
  · rename_i v
    simp [← valid_iff,v]

theorem unresolved_iff : audit s rs ts = .unresolved ↔
    Ready s rs (dates ts) ∧ (courtRange s.hearing).admits none := by
  unfold audit
  rw [← valid_iff]
  split <;> cases courtRange s.hearing <;> cases answers s rs ts <;>
    simp_all [CourtAwardRange.Awards.admits]

theorem invalid_iff : audit s rs ts = .invalid ↔ ¬Ready s rs (dates ts) := by
  unfold audit
  rw [← valid_iff]
  split <;> cases courtRange s.hearing <;> cases answers s rs ts <;> simp_all

end Obligations.Audit.ArchiveRevisionReview
