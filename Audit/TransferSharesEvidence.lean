import Audit.TransferShares

namespace Obligations.Audit.TransferShares
open ClaimTransfer Priority TransferPriority TransferRun TransferReplay TransferDelta
open TransferContinuation (Plan Result chain)
open Surety (Moment)
variable {P : Type} [DecidableEq P]

abbrev Allocation := String → Option Nat

inductive Gap where
  | prior (e : TransferMulti.Failure)
  | dates
  | ledger (e : ClaimTransfer.Issue)
  | source
  | order (e : Problem)
  | evidence (id : String)
  | ambiguous (id : String) (lo hi : Nat)
  | outside (id : String) (lo hi x : Nat)
  deriving DecidableEq

variable {face : Nat} (a : Account String P face) (id : String) (n : Nat)

def select (choice : Option Nat) : Except Gap Nat :=
  let l := low a n
  let h := high a n
  match choice with
  | none => if l = h then .ok l else .error (.ambiguous id l h)
  | some x => if l ≤ x ∧ x ≤ h then .ok x else .error (.outside id l h x)

theorem select_iff (choice : Option Nat) (x : Nat) :
    select a id n choice = .ok x ↔ possible a n x ∧
      (choice = some x ∨ (choice = none ∧ ∀ y, possible a n y → y = x)) := by
  have ord := nonempty a n
  cases choice with
  | none =>
    simp only [select,interval]
    split
    · rename_i eq
      constructor
      · intro same
        cases same
        exact ⟨⟨by omega,by omega⟩,Or.inr ⟨trivial,fun y h => by omega⟩⟩
      rintro ⟨h,_⟩
      exact congrArg Except.ok (by omega : low a n = x)
    · rename_i ne
      constructor
      · intro z; contradiction
      rintro ⟨_,bad|⟨_,all⟩⟩
      · contradiction
      exact False.elim (ne ((all _ ⟨Nat.le_refl _,ord⟩).trans (all _ ⟨ord,Nat.le_refl _⟩).symm))
  | some i =>
    simp [select,interval]
    split <;> simp_all <;> omega

theorem alternatives (h : select a id n none = .error (.ambiguous id (low a n) (high a n))) :
    low a n < high a n ∧ possible a n (low a n) ∧ possible a n (high a n) := by
  have ord := nonempty a n
  simp [select] at h
  simp only [interval]
  exact ⟨by omega,⟨Nat.le_refl _,ord⟩,ord,Nat.le_refl _⟩

def entries (k : Case P) (seen : Moment) (v : Wire P) :=
  (TransferArchive.material k seen).contest.evidence.filter fun f =>
    decide (f.right = v.right ∧ f.receipt = v.id)

def matchesFinding (g : Title P) (rs : List (Title P)) (v : Wire P)
    (units : Nat) (f : DebtorFinding String P) :=
  decide (g.deal = f.firstDeal ∧ (cash v).recipient = f.recipient ∧
    f.knownOn.before v.time = false ∧ f.basis = .established units) &&
    rs.any (fun r => decide (r.deal = f.otherDeal ∧ r.recipient = f.recipient))

def agree (g : Title P) (rs : List (Title P)) (v : Wire P)
    (fs : List (DebtorFinding String P)) : Option Nat :=
  match fs with
  | [] => none
  | f::_ =>
    match f.basis with
    | .reliedOnLetter => none
    | .established u =>
      if u ≤ (cash v).quantity && fs.all (matchesFinding g rs v u) then some u else none

theorem agree_iff (g : Title P) (rs : List (Title P)) (v : Wire P)
    (fs : List (DebtorFinding String P)) (u : Nat) :
    agree g rs v fs = some u ↔ fs ≠ [] ∧ u ≤ (cash v).quantity ∧
      ∀ f ∈ fs, matchesFinding g rs v u f = true := by
  cases fs with
  | nil => simp [agree]
  | cons f fs =>
    constructor
    · intro h
      cases e : f.basis <;> simp only [agree,e] at h <;> try contradiction
      split at h <;> try contradiction
      rename_i good
      cases h
      simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at good
      exact ⟨by simp,good⟩
    rintro ⟨_,cap,all⟩
    have head := all f (.head _)
    simp [matchesFinding] at head
    simp [agree,head.1.2.2.2,cap,List.all_eq_true.mpr all]

/-- Назначение ограничивает обе части фактически зачтённого платежа. -/
def directed (v : Wire P) (x : Nat) :=
  possible a n x ∧ match v.event with
    | .payAllocated pay own => own ≤ pay.quantity ∧ x ≤ own ∧
        used a n - x ≤ pay.quantity - own
    | _ => True

def limits (v : Wire P) : Nat × Nat :=
  match v.event with
  | .payAllocated pay own =>
    if own ≤ pay.quantity then
      (max (low a n) (used a n - (pay.quantity - own)),min (high a n) own)
    else (1,0)
  | _ => (low a n,high a n)

theorem limits_iff (v : Wire P) (x : Nat) :
    directed a n v x ↔ (limits a n v).1 ≤ x ∧ x ≤ (limits a n v).2 := by
  unfold directed limits
  rw [interval]
  cases v.event <;> simp only [and_true] <;> try rfl
  split <;> dsimp only <;> omega

def selectFor (v : Wire P) (choice : Option Nat) : Except Gap Nat :=
  let (l,h) := limits a n v
  if h < l then .error (.evidence v.id) else
  match choice with
  | none => if l = h then .ok l else .error (.ambiguous v.id l h)
  | some x => if l ≤ x ∧ x ≤ h then .ok x else .error (.outside v.id l h x)

theorem selectFor_iff (v : Wire P) (choice : Option Nat) (x : Nat) :
    selectFor a n v choice = .ok x ↔ directed a n v x ∧
      (choice = some x ∨ (choice = none ∧ ∀ y, directed a n v y → y = x)) := by
  simp only [selectFor,limits_iff]
  generalize limits a n v = lh
  obtain ⟨l,h⟩ := lh
  dsimp only
  split
  · constructor
    · intro bad; contradiction
    rintro ⟨w,_⟩
    omega
  rename_i ord
  cases choice with
  | none =>
    simp only
    split
    · constructor
      · intro same
        cases same
        exact ⟨⟨by omega,by omega⟩,Or.inr ⟨trivial,fun y t => by omega⟩⟩
      rintro ⟨t,_⟩
      exact congrArg Except.ok (by omega : l = x)
    · rename_i ne
      constructor
      · intro bad; contradiction
      rintro ⟨_,bad|⟨_,all⟩⟩
      · contradiction
      exact False.elim (ne ((all l (by omega)).trans (all h (by omega)).symm))
  | some i =>
    simp
    split <;> simp_all <;> omega

end Obligations.Audit.TransferShares
