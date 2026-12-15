import Audit.TurnoverRange

namespace Obligations.Audit.SharedReceipts
open ClaimTransfer Bargain AssignmentTurnoverConsistency
open Surety (Moment)
variable {K : Type} [DecidableEq K]
abbrev Rows (K : Type) := List (K × AtOld)

def within (rows : Rows K) (v : K → Nat) :=
  ∀ r ∈ rows, v r.1 ≤ r.2.possibleAssigned

def same (rows : Rows K) (v w : K → Nat) :=
  ∀ r ∈ rows, v r.1 = w r.1

def upTo (p : Nat → Bool) : Nat → Bool
  | 0 => p 0
  | n+1 => p (n+1) || upTo p n

theorem hits (p : Nat → Bool) (n i : Nat) (le : i ≤ n) (ok : p i = true) : upTo p n = true := by
  induction n with
  | zero => have : i = 0 := by omega
            subst i; exact ok
  | succ n ih =>
    rw [upTo,Bool.or_eq_true]
    by_cases h : i = n+1
    · exact .inl (h ▸ ok)
    · exact .inr (ih (by omega))

def enumerate (test : (K → Nat) → Bool) : Rows K → (K → Nat) → Bool
  | [],v => test v
  | (id,lot)::rs,v =>
    upTo (fun n => enumerate test rs (fun k => if k = id then n else v k)) lot.possibleAssigned

theorem found (test : (K → Nat) → Bool) (rows : Rows K) (v : K → Nat)
    (ok : enumerate test rows v = true) : ∃ w, test w = true := by
  induction rows generalizing v with
  | nil => exact ⟨v,ok⟩
  | cons r rs ih =>
    obtain ⟨id,lot⟩ := r
    simp only [enumerate] at ok
    generalize lot.possibleAssigned = bound at ok
    induction bound with
    | zero => exact ih _ ok
    | succ n prev =>
      rw [upTo,Bool.or_eq_true] at ok
      exact ok.elim (fun h => ih _ h) prev

theorem complete (test : (K → Nat) → Bool) (rows : Rows K) (v w : K → Nat)
    (bounded : within rows w)
    (works : ∀ u, (∀ k, u k = w k ∨ u k = v k) → same rows u w → test u = true) :
    enumerate test rows v = true := by
  induction rows generalizing v with
  | nil => exact works v (fun _ => .inr rfl) (by intro r h; cases h)
  | cons r rs ih =>
    obtain ⟨id,lot⟩ := r
    rw [enumerate]
    apply hits _ _ (w id) (bounded _ (.head _))
    apply ih _ (fun r h => bounded r (.tail _ h))
    intro u choices equal
    apply works u
    · intro k
      rcases choices k with h|h
      · exact .inl h
      · split at h
        · subst k; exact .inl h
        · exact .inr h
    · intro row h
      cases h with
      | head => simpa using choices id
      | tail _ hr => exact equal _ hr

def total (rule : CollectionRule) (v : K → Nat) (rows : Rows K) :=
  rows.foldr (fun r n => r.2.owed rule (v r.1) + n) 0

def respects (classify : K → Option Nat) (v : K → Nat) (rows : Rows K) :=
  within rows v ∧ ∀ r ∈ rows, ∀ n, classify r.1 = some n → v r.1 = n

theorem local_balance (rule : CollectionRule) (classify : K → Option Nat) (v : K → Nat)
    (rows : Rows K) (ok : respects classify v rows) :
    PossibleBalance rule classify rows (total rule v rows) := by
  induction rows with
  | nil => exact .empty
  | cons r rows ih =>
    obtain ⟨id,lot⟩ := r
    exact .receipt (q := v id) (ok.1 _ (.head _)) (ok.2 _ (.head _))
      (ih ⟨fun r h => ok.1 _ (.tail _ h),fun r h => ok.2 _ (.tail _ h)⟩)

def unique : Rows K → Rows K
  | [] => []
  | r::rs => r :: (unique rs).filter (fun x => decide (x.1 ≠ r.1))

theorem selected (rows : Rows K) :
    (∀ x ∈ unique rows, x ∈ rows) ∧ ∀ x ∈ rows, ∃ y ∈ unique rows, y.1 = x.1 := by
  induction rows with
  | nil => simp [unique]
  | cons r rs ih =>
    rw [unique]
    constructor
    · intro x h
      cases h with
      | head => exact .head _
      | tail _ hx => exact .tail _ (ih.1 x (List.mem_filter.mp hx).1)
    · intro x hx
      by_cases e : x.1 = r.1
      · exact ⟨r,.head _,e.symm⟩
      cases hx with
      | head => contradiction
      | tail _ h =>
        obtain ⟨y,m,eq⟩ := ih.2 x h
        exact ⟨y,.tail _ (List.mem_filter.mpr ⟨m,by simp [eq,e]⟩),eq⟩

def solve (rows : Rows K) (test : (K → Nat) → Bool) :=
  enumerate test (unique rows) (fun _ => 0)

theorem exact (rows : Rows K) (test : (K → Nat) → Bool)
    (bound : ∀ w, test w = true → within rows w)
    (dep : ∀ w u, test w = true → same rows u w → test u = true) :
    solve rows test = true ↔ ∃ w, test w = true := by
  constructor
  · exact found test _ _
  · rintro ⟨w,h⟩
    refine complete _ _ _ w (fun x m => bound w h x ((selected rows).1 x m)) ?_
    intro u _ eq
    apply dep w u h
    intro x m
    obtain ⟨y,hy,e⟩ := (selected rows).2 x m
    rw [← e]
    exact eq y hy

def valid (classify : K → Option Nat) (v : K → Nat) (rows : Rows K) :=
  rows.all fun r => decide (v r.1 ≤ r.2.possibleAssigned) &&
    decide (classify r.1 = none ∨ classify r.1 = some (v r.1))

theorem valid_iff (classify : K → Option Nat) (v : K → Nat) (rows : Rows K) :
    valid classify v rows = true ↔ respects classify v rows := by
  simp only [valid,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · intro h
    refine ⟨fun r m => (h r m).1,?_⟩
    intro r m n e
    simpa [e,eq_comm] using (h r m).2
  · intro h r m
    refine ⟨h.1 r m,?_⟩
    cases e : classify r.1 with
    | none => exact .inl rfl
    | some n => exact .inr (congrArg some (h.2 r m n e).symm)

theorem total_same (rule : CollectionRule) (v w : K → Nat) (rows : Rows K)
    (eq : same rows v w) : total rule v rows = total rule w rows := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    change r.2.owed rule (v r.1) + total rule v rs = r.2.owed rule (w r.1) + total rule w rs
    rw [eq r (.head _),ih (fun x m => eq x (.tail _ m))]

end Obligations.Audit.SharedReceipts
