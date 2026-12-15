import Audit.BookBondLimit
import Obligations.Death
namespace Obligations.Audit.BookCoincide
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 512
open BookParties ClaimTransfer ClaimTransfer.Statutory
open Surety (Moment)
variable {K P I A : Type}

theorem traverse {E X Y : Type} (ok : Y → Prop)
    (xs : List X) (acc : Y) (step : X → Y → Except E (ForInStep Y)) (out : Y)
    (start : ok acc)
    (h : forIn xs acc step = .ok out)
    (preserve : ∀ x ∈ xs, ∀ y, ok y → ∀ z, step x y = .ok z →
      match z with | .yield r | .done r => ok r) : ok out := by
  induction xs generalizing acc with
  | nil =>
    change Except.ok acc = Except.ok (ε := E) out at h
    cases h; exact start
  | cons x xs ih =>
    simp only [forIn,List.forIn,List.forIn.loop,bind,Except.bind,pure,Except.pure] at h
    cases e : step x acc with
    | error err => rw [e] at h; contradiction
    | ok z =>
      have p := preserve x (.head _) _ start z e
      rw [e] at h
      cases z with
      | done u => cases h; exact p
      | yield u => exact ih u p h (fun i m => preserve i (.tail _ m))

def outward (xs : List (Obligation P A)) :=
  ∀ x ∈ xs, x.debtor ≠ x.creditor

abbrev Index (xs : List (Obligation P A)) := { x // x ∈ xs }

def exactRights (xs : List (Obligation P A)) (q : Query P A) :=
  ∃ x ∈ xs, x.MatchesClaim q.claimant q.respondent q.content

def faithful (xs : List (Obligation P A)) :=
  xs = [] ∨ ∃ r : Relation P A (Index xs), ∀ q, right r q ↔ exactRights xs q

theorem faith_iff (xs : List (Obligation P A)) : faithful xs ↔ outward xs := by
  constructor
  · rintro (rfl|⟨r,h⟩)
    · simp [outward]
    intro x m e
    exact BookBond.no_self r x.creditor x.content ((h _).mpr ⟨x,m,rfl,e.symm,rfl⟩)
  intro out
  cases xs with
  | nil => exact .inl rfl
  | cons x xs =>
    let r : Relation P A (Index (x::xs)) :=
      ⟨fun i => i.val,⟨x,.head _⟩,fun i => out _ i.property,fun _ => False,fun _ _ _ => False⟩
    refine Or.inr ⟨r,fun q => ?_⟩
    constructor
    · rintro ⟨i,(e|⟨_,_,bad⟩),rest⟩
      · exact ⟨_,i.property,e,rest⟩
      contradiction
    rintro ⟨i,m,e,rest⟩
    exact ⟨⟨i,m⟩,.inl e,rest⟩

theorem acquired [DecidableEq P] {n : Nat} (s : Account K P n)
    (c : Claim K P I) (perform : I → Nat → A) (x : Obligation P A)
    (h : s.claim c perform = some x) : x.debtor ≠ x.creditor := by
  simp only [Account.claim,Claim.duty,Money.paymentDuty] at h
  split at h
  · contradiction
  rename_i ne
  split at h
  · contradiction
  cases h
  exact Ne.symm (fun e => ne (by simpa using e))

end Obligations.Audit.BookCoincide
