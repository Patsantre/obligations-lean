import Audit.BookOrderVolume
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I K : Type} [DecidableEq P]
namespace Timeline
namespace Slices

open Subsidiary (Portion)
open PortionPartitionConsistency
variable (xs : List (Offer P)) (d : Debt String) (t : Title P)

def titles := distinct (xs.map Offer.title)
def addUp {A : Type} (f : A → Nat) : List A → Nat
  | [] => 0
  | y :: ys => f y + addUp f ys

theorem once (ys : List (Title P)) (t : Title P) :
    addUp (fun s => if some t = some s then 1 else 0) (distinct ys) =
      if t ∈ ys then 1 else 0 := by
  induction ys with
  | nil => simp [distinct,addUp]
  | cons y ys ih =>
    rw [distinct]
    by_cases h : y ∈ ys
    · rw [if_pos h,ih]
      by_cases e : t = y
      · simp [e,h]
      simp [e]
    rw [if_neg h,addUp,ih]
    by_cases e : t = y
    · simp [e,h]
    simp [e]

def settled := ∀ x ∈ xs, totalOn (owner xs) x

theorem assigned_unit (ok : settled xs) (u : Nat) :
    addUp (fun s => if owner xs d u = some s then 1 else 0) (titles xs) =
      if hit xs d (fun _ => true) u then 1 else 0 := by
  cases h : owner xs d u with
  | some t =>
    obtain ⟨⟨x,m,a,rfl⟩,_⟩ := (owner_exact ..).mp h
    rw [titles,once,if_pos (List.mem_map_of_mem Offer.title m),
      if_pos ((hit_exact ..).mpr ⟨x,m,a,rfl⟩)]
  | none =>
    have empty : hit xs d (fun _ => true) u ≠ true := by
      intro yes
      obtain ⟨x,m,⟨eq,a⟩,_⟩ := (hit_exact ..).mp yes
      obtain ⟨t,e⟩ := ok x m u ⟨rfl,a⟩
      rw [eq,h] at e
      contradiction
    rw [if_neg empty]
    generalize titles xs = ts
    induction ts <;> simp_all [addUp]

theorem exchange (ts : List (Title P)) (f g : Title P → Nat) :
    addUp (fun s => f s + g s) ts = addUp f ts + addUp g ts := by
  induction ts with
  | nil => rfl
  | cons x xs ih => simp only [addUp,ih]; omega

theorem all_amounts (ok : settled xs) (p : Portion) :
    addUp (fun s => acquired xs d s p) (titles xs) =
      p.covered (regions xs d (fun _ => true)) := by
  simp only [amount_exact,covered_exact]
  generalize p.hi - p.lo = n
  induction n with
  | zero =>
    generalize titles xs = ts
    induction ts <;> simp_all [addUp,unitSum]
  | succ n ih =>
    simp only [unitSum]
    rw [exchange,ih,assigned_unit xs d ok]
    rfl
end Slices
end Timeline
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
