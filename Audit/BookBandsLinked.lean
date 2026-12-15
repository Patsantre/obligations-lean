import Audit.BookBandsDecision
namespace Obligations.Audit.BookBands
open Surety.Deadline

open Surety
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]
  (t : Terms Id Party) (key : Id) (tr : Nat) (part : Component)
  (w : Window) (day : Nat) (m : Moment) (xs : List (Submission Id Party))

variable (u : Band) (certain : Bool) (i : Nat)
local notation "U" => protectedUnit t key tr part w day (some m)
local notation "S" => supports t key tr part w day (some m)
variable (f : Submission Id Party)
local notation "collect" => fun ys => gather t key tr part w day (some m) ys (MProd.mk empty empty)
local notation "detail" => protection t key tr part u w day xs (some m)

def linkedBands :=
  unionAt w day (some m) u ⟨((collect) [f]).1,((collect) xs).2⟩ certain

def share := coveredUnits u (linkedBands t key tr part w day m xs u certain f)

def linkedUnit :=
  inside u i ∧ S false certain i f ∧ (day ≤ w.last ∨ present t key tr part w day (some m) xs true certain i)

theorem linked_exact (active : m.day ≤ day) :
    inside u i ∧ hit (linkedBands t key tr part w day m xs u certain f) i ↔
      linkedUnit t key tr part w day m xs u certain i f := by
  have a : hit (bands certain ((collect) xs).snd) i ↔ present t key tr part w day (some m) xs true certain i :=
    collected t key tr part w day (some m) xs certain i true
  have b : hit (bands certain ((collect) [f]).fst) i ↔ S false certain i f := by
    have e := collected t key tr part w day (some m) [f] certain i false
    simpa [present,seen] using e
  simp only [linkedBands,unionAt,hit_intersections,limit,scope,Option.any,decide_eq_true active,
    if_true,b,linkedUnit]
  split
  · next e => simp [complete_hit,e]
  · next e => simp [a,e,and_comm]

theorem share_count (active : m.day ≤ day) :
    share t key tr part w day m xs u certain f =
      count (fun j => linkedUnit t key tr part w day m xs u certain j f) u.past := by
  rw [share,covered_exact]
  exact congr_count _ (fun j _ => linked_exact _ _ _ _ _ _ _ _ _ _ j _ active)

theorem linked_union (active : m.day ≤ day) :
    U xs u certain i ↔ ∃ g ∈ xs, linkedUnit t key tr part w day m xs u certain i g := by
  rw [decomposition _ _ _ _ _ _ _ _ _ _ _ active]
  constructor
  · rintro ⟨h,g,mem,a,b⟩
    exact ⟨g,mem,h,a,b⟩
  rintro ⟨g,mem,h,a,b⟩
  exact ⟨h,g,mem,a,b⟩

end Obligations.Audit.BookBands
