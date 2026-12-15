import Audit.BookAccessoryRepair
namespace Obligations.Audit.BookAccessory
open Security
variable {K P W : Type} [DecidableEq K] {n : Nat}

structure Observation where
  balance : Nat
  covered : Nat

def compatible (o : Observation) (cap : Nat) := o.covered = min o.balance cap

def lower : List Observation → Nat
  | [] => 0
  | o :: os => max o.covered (lower os)

def sameLimit (os : List Observation) (cap : Nat) := ∀ o ∈ os, compatible o cap

theorem upper_bound (os : List Observation) (cap : Nat) :
    lower os ≤ cap ↔ ∀ o ∈ os, o.covered ≤ cap := by
  induction os with
  | nil => simp [lower]
  | cons o os ih => simp [lower,Nat.max_le,List.mem_cons,ih]

theorem limit_iff (os : List Observation) (cap : Nat) :
    sameLimit os cap ↔ lower os ≤ cap ∧ ∀ o ∈ os,
      o.covered ≤ o.balance ∧ (o.covered < o.balance → cap = o.covered) := by
  rw [upper_bound]
  constructor
  · intro h
    constructor <;> intro o m <;> have e := h o m <;> unfold compatible at e <;> omega
  rintro ⟨le,u⟩ o m
  have x := le o m
  have y := u o m
  unfold compatible
  omega

theorem minimum_limit (os : List Observation) :
    (∃ cap, sameLimit os cap) ↔ sameLimit os (lower os) := by
  refine ⟨?_,fun h => ⟨_,h⟩⟩
  rintro ⟨cap,h⟩
  obtain ⟨a,b⟩ := (limit_iff _ _).mp h
  apply (limit_iff _ _).mpr
  refine ⟨Nat.le_refl _,fun o m => ⟨(b o m).1,?_⟩⟩
  intro lt
  have x := (b o m).2 lt
  have y := (upper_bound os _).mp (Nat.le_refl _) o m
  omega

theorem fixed_iff (os : List Observation) (ok : sameLimit os (lower os)) :
    (∀ cap, sameLimit os cap → cap = lower os) ↔ ∃ o ∈ os, o.covered < o.balance := by
  constructor
  · intro u
    apply Classical.byContradiction
    intro no
    have e : sameLimit os (lower os + 1) := by
      apply (limit_iff _ _).mpr
      exact ⟨by omega,fun o m => ⟨(((limit_iff _ _).mp ok).2 o m).1,
        fun lt => False.elim (no ⟨o,m,lt⟩)⟩⟩
    have := u _ e
    omega
  rintro ⟨o,m,lt⟩ cap h
  exact ((((limit_iff _ _).mp h).2 o m).2 lt).trans
    ((((limit_iff _ _).mp ok).2 o m).2 lt).symm

def readAmount : Backing → Nat
  | .accessory _ a => a
  | _ => 0

theorem surety_limit (p : Position K P) (cap : Nat) :
    readAmount ((Instrument.mk p.id .surety true (some cap) false true).backing p) =
      min p.balance cap := by
  simp [Instrument.backing,Instrument.recognizes,Option.elim]
  split <;> simp_all [readAmount]

end Obligations.Audit.BookAccessory
