import Audit.ArchiveStatements
import Audit.ArchiveDecisionTests

namespace Obligations.Audit.ArchiveReview
open ArchiveCalendar ArchiveInputs ArchiveDecision ArchiveStatements CourtArchiveRealization
open CourtAwardParagraphs CourtAwardRange CourtAwardCandidates
variable {K P : Type} [DecidableEq K] [DecidableEq P]
variable (s : Source K P)

def statement (t : Detail) := amountsDue t.total t.penalty t.damages
def shows (t : Detail) := (t.toObservation.fromFile s.file).file.penalty.isSome

def agrees (n : Nat) (t : Detail) :=
  match (canonical s (some n)).balances t.cut t.known with
  | none => false
  | some (p,d) => decide (p+d = t.total) && t.accepts (p,d)

theorem agrees_iff (n : Nat) (t : Detail) :
    agrees s n t = true ↔ statement t (some n) ((canonical s (some n)).balances t.cut t.known) := by
  unfold agrees statement amountsDue
  cases (canonical s (some n)).balances t.cut t.known with
  | none => simp
  | some pair =>
    obtain ⟨p,d⟩ := pair
    cases a : t.penalty <;> cases b : t.damages <;> simp [Detail.accepts,a,b,and_assoc] <;> simp [eq_comm]

variable (ts : List Detail)
def Answer (n : Nat) :=
  ∃ o, o.choice = some n ∧ (courtRange s.hearing).admits o.choice ∧
    ∀ t ∈ ts, Holds s Detail.toObservation statement o t

def pool :=
  if ts.any (shows s) then (selected s).toList else amounts (courtRange s.hearing)

def Good := ∀ t ∈ ts, check s t.toObservation = true

theorem pool_iff (ok : Good s ts) (n : Nat) :
    n ∈ pool s ts ↔ (courtRange s.hearing).admits (some n) ∧
      ∀ t ∈ ts, AtDate s t.toObservation (canonical s (some n)) := by
  unfold pool
  split
  · rename_i h
    obtain ⟨t,m,v⟩ := List.any_eq_true.mp h
    obtain ⟨r,e⟩ := Option.isSome_iff_exists.mp v
    have eq := binding s _ ((check_iff ..).mp (ok t m)) r e
    rw [eq]
    simp only [Option.toList,List.mem_cons,List.not_mem_nil,or_false]
    constructor
    · rintro rfl
      rw [← eq]
      exact ⟨allowed s,fun u k => all_dates _ _ (ok u k)⟩
    · rintro ⟨_,all⟩
      exact Option.some.inj (((all t m).2 _ (.head _)).2.2.1 r e)
  · rename_i no
    rw [amounts_exact]
    refine ⟨fun h => ⟨h,?_⟩,And.left⟩
    intro t m
    apply (single _ _ ((check_iff ..).mp (ok t m)) _).mpr
    exact ⟨h,fun r e => False.elim (no (List.any_eq_true.mpr
      ⟨t,m,Option.isSome_iff_exists.mpr ⟨r,e⟩⟩))⟩

def accepted := (pool s ts).filter fun n => ts.all (agrees s n)

theorem accepted_iff (ok : Good s ts) (n : Nat) :
    n ∈ accepted s ts ↔ Answer s ts n := by
  rw [accepted,List.mem_filter,pool_iff _ _ ok,List.all_eq_true]
  constructor
  · rintro ⟨⟨allowed,all⟩,parts⟩
    exact ⟨canonical s (some n),rfl,allowed,fun t m => ⟨all t m,(agrees_iff ..).mp (parts t m)⟩⟩
  · rintro ⟨o,choice,allowed,all⟩
    rw [choice] at allowed
    have norm (t) (m : t ∈ ts) : Holds s Detail.toObservation statement (canonical s (some n)) t := by
      have valid := (check_iff ..).mp (ok t m)
      obtain ⟨w,part⟩ := all t m
      rw [determined _ _ valid _ w,choice] at part
      rw [← choice]
      exact ⟨normalize _ _ valid _ w,by rw [choice]; exact part⟩
    exact ⟨⟨allowed,fun t m => (norm t m).1⟩,fun t m => (agrees_iff ..).mpr (norm t m).2⟩

inductive Result where
  | invalid
  | unresolved
  | amounts (ns : List Nat)
  deriving DecidableEq

def audit :=
  if ts.all (fun t => check s t.toObservation) then
    if courtRange s.hearing = .openMinimum then Result.unresolved
    else .amounts (accepted s ts)
  else .invalid

theorem invalid_iff : audit s ts = .invalid ↔ ¬Good s ts := by
  simp [audit,Good,List.all_eq_true]
  split <;> simp_all

theorem unresolved_iff : audit s ts = .unresolved ↔
    Good s ts ∧ (courtRange s.hearing).admits none := by
  unfold audit
  have e : (ts.all fun t => check s t.toObservation) = true ↔ Good s ts := List.all_eq_true
  split <;> rename_i v <;> cases courtRange s.hearing <;> simp_all [Awards.admits]

theorem conflict_iff : audit s ts = .amounts [] ↔
    Good s ts ∧ courtRange s.hearing ≠ .openMinimum ∧ ¬∃ n, Answer s ts n := by
  unfold audit
  have e : (ts.all fun t => check s t.toObservation) = true ↔ Good s ts := List.all_eq_true
  split
  · rename_i yes
    have ok := e.mp yes
    split
    · simp_all
    · rename_i h
      simp only [Result.amounts.injEq,ok,h,ne_eq,not_false_eq_true,true_and]
      constructor
      · rintro e ⟨n,w⟩
        have m := (accepted_iff _ _ ok n).mpr w
        rw [e] at m
        contradiction
      · intro no
        cases e : accepted s ts with
        | nil => rfl
        | cons n ns =>
          exact False.elim (no ⟨n,(accepted_iff _ _ ok n).mp (by rw [e]; exact .head _)⟩)
  · simp_all

section Examples
open ArchiveDecisionTests
def rows (x y : Nat) : List Detail := [⟨early,none,some x⟩,⟨later,none,some y⟩]

theorem reviewed :
    audit ordinary (rows 4 0) = .amounts [16] ∧
    audit ordinary (rows 0 4) = .amounts [] ∧
    audit ordinary [⟨early,none,some 4⟩] = .amounts [16] ∧
    audit (tiny .bookGap) [⟨early,none,none⟩] = .unresolved ∧
    audit (tiny .keepMinimum) [⟨early,none,none⟩] = .amounts [1] ∧
    audit (tiny .bookGap) [⟨later,none,none⟩] = .invalid :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end Examples
end Obligations.Audit.ArchiveReview
