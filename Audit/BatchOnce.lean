import Audit.BatchRows

namespace Obligations.Audit.BatchOnce
open BatchRows BatchDelta Setoff Discharge ConfirmedCoverage
open Surety (Moment)
variable {P : Type} [DecidableEq P]
variable (k : Target String P) (u : Nat) (seen : Moment)
variable {base : Book String P}

theorem excludes (s : Stage P) (w : Working base seen) (side : Bool)
    (same : key s side = k) (openNow : opened seen s w side u) :
    ¬ evidence k u s.decision seen w.book.records := by
  rintro ⟨id,p,r,m,posted,hit⟩
  obtain ⟨c,ys,h,read,pos⟩ := openNow
  rw [same] at h
  have found : ∃ d, w.book.findDuty k = .ok d := by
    cases e : w.book.findDuty k with
    | ok d => exact ⟨d,rfl⟩
    | error err => simp [Book.history,e,bind,Except.bind] at h
  obtain ⟨d,find⟩ := found
  have old := (JournalRecords.confirmed _ _ _ _ _ d c find h p r m posted).2
  obtain ⟨e,mem,yes,rfl⟩ := (member ..).mp old
  have zero := OpenPartsConsistency.confirmed_unit_excluded c _ _ _ .atEvent false
    ys u read e mem yes hit
  exact Nat.not_lt_of_ge (Nat.le_of_eq zero) pos

def Safe (w : Working base seen) (xs : List (Stage P)) :=
  uses k u w.book.records ≤ uses k u base.records + 1 ∧
  (uses k u base.records < uses k u w.book.records →
    ∀ t ∈ xs, evidence k u t.decision seen w.book.records)

theorem step (s : Stage P) (xs : List (Stage P)) (w z : Working base seen)
    (different : s.notice.active.target ≠ s.notice.passive.target)
    (date : s.decision.before s.effective = false)
    (later : ∀ t ∈ xs, t.earlier s = false)
    (prev : Safe k u seen w (s :: xs)) (run : s.post w seen = .ok z) :
    Safe k u seen z xs := by
  have trace := post seen s w z run
  have eq := total k u trace
  have inc := increments seen s w z run
  obtain ⟨a,b,c⟩ := inc.step true u
  obtain ⟨x,y,h⟩ := inc.step false u
  have growth : uses k u z.book.records ≤ uses k u w.book.records + 1 ∧
      (uses k u w.book.records < uses k u z.book.records →
        ¬ evidence k u s.decision seen w.book.records) := by
    by_cases active : s.notice.active.target = k
    · have passive : s.notice.passive.target ≠ k := fun e => different (active.trans e.symm)
      rw [if_pos active,if_neg passive,if_pos active,if_neg passive] at eq
      exact ⟨by omega,fun lt => excludes k u seen s w true active (c (by omega))⟩
    by_cases passive : s.notice.passive.target = k
    · rw [if_neg active,if_pos passive,if_neg active,if_pos passive] at eq
      exact ⟨by omega,fun lt => excludes k u seen s w false passive (h (by omega))⟩
    rw [if_neg active,if_neg passive,if_neg active,if_neg passive] at eq
    exact ⟨by omega,fun lt => False.elim (by omega)⟩
  by_cases used : uses k u base.records < uses k u w.book.records
  · have old := prev.2 used s (.head _)
    have noninc := Nat.le_of_not_gt (fun lt => growth.2 lt old)
    refine ⟨Nat.le_trans noninc prev.1,?_⟩
    intro _ t m
    obtain ⟨id,p,r,mem,posted,hit⟩ := prev.2 used t (.tail _ m)
    exact ⟨id,p,r,keep trace r mem,posted,hit⟩
  refine ⟨by omega,?_⟩
  intro more t m
  have order : t.decision.before s.decision = false := by
    have cmp := later t m
    simp [Stage.earlier] at cmp
    exact cmp.1
  have time : t.decision.before s.effective = false := by
    simp [Moment.before] at date order ⊢
    omega
  exact support k u t.decision time trace (by omega)

def Valid (s : Stage P) :=
  s.notice.active.target ≠ s.notice.passive.target ∧ s.decision.before s.effective = false

theorem chain (xs : List (Stage P)) (w z : Working base seen) (sorted : Chronological xs)
    (valid : ∀ s ∈ xs, Valid s) (prev : Safe k u seen w xs)
    (run : PostedInSequence seen xs w z) : uses k u z.book.records ≤ uses k u base.records + 1 := by
  induction xs generalizing w with
  | nil => cases run; exact prev.1
  | cons s xs ih =>
    obtain ⟨next,h,_,tail⟩ := run
    obtain ⟨diff,time⟩ := valid s (.head _)
    exact ih next sorted.2 (fun t m => valid t (.tail _ m))
      (step k u seen s xs w next diff time sorted.1 prev h) tail

theorem replay (xs : List (Stage P)) (b : Book String P) (ns : List (Notice P))
    (l : Result P) (sorted : Chronological xs) (valid : ∀ s ∈ xs, Valid s)
    (run : ReplayedInOrder b ns seen xs l) :
    uses k u l.book.records ≤ uses k u (sourceBook b (ns.eraseDups.map (·.id))).records + 1 := by
  obtain ⟨last,h,rfl⟩ := run
  apply chain k u seen xs _ last sorted valid _ h
  exact ⟨Nat.le_succ _,fun lt => False.elim (Nat.lt_irrefl _ lt)⟩

end Obligations.Audit.BatchOnce
