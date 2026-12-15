import Audit.BookSiteTests
import Audit.BookEarlyRegisterComplete
namespace Obligations.Audit.BookSiteRegister
open PlaceOfPerformance BookSite
open PerformanceCosts (Role)
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

structure Version where
  debtor : Nat
  creditor : Nat
  kind : Kind Nat
  special : Evidence Nat
  moves : List (Move Nat)

def duty : Obligation Role Unit := ⟨.debtor,.creditor,.perform ()⟩
def address (v : Version) : Role → Nat
  | .debtor => v.debtor
  | .creditor => v.creditor

variable (v : Version)

def fallback : Nat :=
  match v.kind with
  | .immovable p | .withCarriage p | .businessGoods p true | .wire p => p
  | .cash => v.creditor
  | _ => v.debtor

theorem fallbackExact : initialPlace duty (address v) v.kind = fallback v := by
  have sixAt := six duty (address v)
  unfold fallback
  cases v.kind with
  | immovable p => exact (sixAt p).1
  | withCarriage p => exact (sixAt p).2.1
  | businessGoods p known =>
    cases known
    · rfl
    exact (sixAt p).2.2.1
  | cash => exact (sixAt 0).2.2.2.1
  | wire p => exact (sixAt p).2.2.2.2.1
  | other => exact (sixAt 0).2.2.2.2.2

def sources : List Source := [.law,.otherLegalAct,.contract,.custom,.natureOfDuty]
def collect (e : Evidence Nat) (xs : List Source) := xs.filterMap e
def origin := ((collect v.special sources).head?).getD (fallback v)
def consistent := sources.all fun i => (v.special i).elim true fun p => decide (p = origin v)

theorem collected (xs : List Source) (p : Nat) :
    p ∈ collect v.special xs ↔ ∃ i ∈ xs, v.special i = some p := by
  induction xs with
  | nil => simp [collect,List.filterMap]
  | cons i xs ih =>
    have step : (∃ j ∈ i::xs, v.special j = some p) ↔
        v.special i = some p ∨ ∃ j ∈ xs, v.special j = some p := by
      simp only [List.mem_cons]
      constructor
      · rintro ⟨j,rfl|h,k⟩
        · exact Or.inl k
        exact Or.inr ⟨j,h,k⟩
      rintro (k|⟨j,h,k⟩)
      · exact ⟨i,Or.inl rfl,k⟩
      exact ⟨j,Or.inr h,k⟩
    rw [step,← ih]
    cases e : v.special i <;> simp [collect,List.filterMap,e,eq_comm]

theorem selected : resolves duty (address v) v.kind v.special (origin v) ↔ consistent v = true := by
  have all (i : Source) : i ∈ sources := by cases i <;> simp [sources]
  rw [consistent,List.all_eq_true]
  constructor
  · intro h i _
    cases e : v.special i with
    | none => rfl
    | some p => exact decide_eq_true (show p = origin v from h.1 i p e)
  intro h
  constructor
  · intro i p e
    have yes := h i (all i)
    rw [e] at yes
    exact of_decide_eq_true yes
  intro empty
  rw [fallbackExact]
  simp [origin,collect,sources,empty,List.filterMap]

theorem noCollision : consistent v = true ↔ ¬ collision v.special := by
  constructor
  · intro h
    exact (exists_place duty (address v) v.kind v.special).mp ⟨_,(selected v).mpr h⟩
  intro ok
  rw [consistent,List.all_eq_true]
  intro i hi
  cases e : v.special i with
  | none => rfl
  | some a =>
    apply decide_eq_true
    unfold origin
    have mem := (collected v sources a).mpr ⟨i,hi,e⟩
    cases h : collect v.special sources with
    | nil => simp [h] at mem
    | cons b xs =>
      obtain ⟨j,_,hit⟩ := (collected v sources b).mp (by rw [h];simp)
      exact Classical.byContradiction fun ne => ok ⟨i,j,a,b,e,hit,ne⟩

theorem originExact (p : Nat) :
    resolves duty (address v) v.kind v.special p ↔ consistent v = true ∧ p = origin v := by
  constructor
  · intro h
    have yes := (noCollision v).mpr ((exists_place duty (address v) v.kind v.special).mp ⟨p,h⟩)
    exact ⟨yes,one_place _ _ _ _ _ _ h ((selected v).mpr yes)⟩
  rintro ⟨h,rfl⟩
  exact (selected v).mpr h

end Obligations.Audit.BookSiteRegister
