import Audit.BookOrderUnit
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I K : Type} [DecidableEq P]
namespace Timeline
namespace Slices


variable (xs : List (Offer P))
def marks := 0 :: xs.bind (fun x => [x.lo,x.hi])

def floorAt (u : Nat) : List Nat → Nat
  | [] => 0
  | x :: tail => if x ≤ u then max x (floorAt u tail) else floorAt u tail

theorem floor_spec (u : Nat) (ks : List Nat) :
    floorAt u ks ≤ u ∧ (floorAt u ks = 0 ∨ floorAt u ks ∈ ks) ∧
      ∀ k ∈ ks, k ≤ u → k ≤ floorAt u ks := by
  induction ks with
  | nil => simp [floorAt]
  | cons x tail ih =>
    rw [floorAt]
    obtain ⟨le,mem,high⟩ := ih
    split
    · refine ⟨by omega,?_,?_⟩
      · by_cases l : floorAt u tail ≤ x
        · rw [show max x (floorAt u tail) = x by omega]
          exact .inr (.head _)
        rw [show max x (floorAt u tail) = floorAt u tail by omega]
        exact mem.imp_right (List.Mem.tail _)
      intro k m h
      rcases List.mem_cons.mp m with rfl|a
      · omega
      have := high k a h
      omega
    refine ⟨le,mem.imp_right (List.Mem.tail _),?_⟩
    intro k m h
    rcases List.mem_cons.mp m with rfl|a
    · omega
    exact high k a h

def anchor (u : Nat) := floorAt u (marks xs)

theorem marked (u : Nat) : anchor xs u ∈ marks xs := by
  rcases (floor_spec u (marks xs)).2.1 with h|m
  · rw [anchor,h]; exact .head _
  exact m

theorem stable (d : Debt String) (u : Nat) (x : Offer P) (h : x ∈ xs) :
    active d u x ↔ active d (anchor xs u) x := by
  have l : x.lo ∈ marks xs := .tail _ ((Composition.member_bind ..).mpr ⟨x,h,.head _⟩)
  have r : x.hi ∈ marks xs := .tail _ ((Composition.member_bind ..).mpr ⟨x,h,.tail _ (.head _)⟩)
  obtain ⟨le,_,high⟩ := floor_spec u (marks xs)
  have a := high _ l
  have b := high _ r
  unfold active anchor
  apply and_congr_right
  intro _
  omega

theorem fixed_owner (d : Debt String) (u : Nat) (t : Title P) :
    owner xs d u = some t ↔ owner xs d (anchor xs u) = some t := by
  rw [owner_exact,owner_exact]
  constructor
  · rintro ⟨⟨x,m,a,e⟩,f⟩
    exact ⟨⟨x,m,(stable xs d u x m).mp a,e⟩,fun y n b => f y n ((stable xs d u y n).mpr b)⟩
  rintro ⟨⟨x,m,a,e⟩,f⟩
  exact ⟨⟨x,m,(stable xs d u x m).mpr a,e⟩,fun y n b => f y n ((stable xs d u y n).mp b)⟩
end Slices
end Timeline
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
