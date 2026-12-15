import Audit.BookEliminateDynamic
import Audit.BookCoherenceFrozen
namespace Obligations.Audit.BookEliminate
open BookFill BookFill.Identity
set_option maxRecDepth 8192
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
variable {Id Party I : Type} [DecidableEq Id] [DecidableEq Party] {r : Profile}
variable (d : Case Id Party r)
local notation "D" => rest d.terms d.rows
local notation "R" => refsAt (location d.p d.cut d.day D)
local notation "W" => whole d.p d.out d.a d.b d.other d.cut d.day d.amount D
local notation "F" => BookColumns.book R W
local notation "A" => fun xs => assess (stamp d.cut d.day xs) r
set_option maxHeartbeats 1500000
local notation "U" => index R (paragraph Tag.suit,())
local notation "M" => registry R (BookColumns.plan R W) (domain (histories d.cut d.day) r)
local notation "L" => fun xs => lo d.amount (summaryOf d.out d.cut d.day xs)

open BookCoherence
local notation "PlanD" => BookColumns.plan R W
local notation "ScopeD" => histories d.cut d.day


local notation "Same" => fun (_ : Assessment (Lawsuits Id Party) Unit) (_ : BookSuretyPayment.Key ⊕ d.X) => ()
local notation "B" => stamp d.cut d.day
local notation "J" => (paragraph Tag.suit,())

def pair (xs : Lawsuits Id Party) :=
  ∃ w, answers R PlanD (Same) r ((B) []) J w ∧ answers R PlanD (Same) r ((B) xs) J w

theorem pair_zero (xs : Lawsuits Id Party) (h : pair d xs) : (L) xs = 0 := by
  obtain ⟨w,empty,other⟩ := h
  have one (ys) (hit : answers R PlanD (Same) r ((B) ys) J w) :
      ∃ n : Nat, (L) ys ≤ n ∧ n ≤ hi d.amount (summaryOf d.out d.cut d.day ys) ∧
        w ⟨.inl (.inl .surviving),()⟩ = some n := by
    have on := active d.p d.out d.a d.b d.other d.cut d.day d.amount d.terms d.rows
      (paragraph Tag.suit) ((B) ys)
    obtain ⟨v,_,g,e⟩ := hit on
    change Nat at v
    have z := (BookChronology.range d.cut d.day d.amount (summaryOf d.out d.cut d.day ys) v).mp g
    exact ⟨v,z.1,z.2,e (.inl .surviving) _ rfl⟩
  obtain ⟨x,_,a,b⟩ := one [] empty
  obtain ⟨y,c,_,e⟩ := one xs other
  have eq : x = y := Option.some.inj (b.symm.trans e)
  change x ≤ min d.amount 0 at a
  exact Nat.eq_zero_of_le_zero (Nat.le_trans c (by omega))

theorem frozen_pair105 :
    screened R PlanD (Same) r ScopeD ↔ ∀ xs, pair d xs := by
  rw [screen_exact]
  constructor
  · rintro ⟨_,w,h⟩ xs
    exact ⟨w,h ((B) []) rfl J,h ((B) xs) rfl J⟩
  exact fun h => (frozen_exact d).mpr (fun xs => pair_zero d xs (h xs))

def responsive := screened R PlanD (byDocket d) r ScopeD

theorem responsive105 : responsive d := (screen_exact ..).mpr (one_archive105 d)

open BookFill.ChargeTests
set_option maxHeartbeats 4500000

theorem actual105 (n : Int) (hn : 0 ≤ n ∧ n ≤ 30) :
    responsive (instanceAtDate n hn false) ∧ ¬ pair (instanceAtDate n hn false) [later] := by
  refine ⟨responsive105 _,?_⟩
  intro h
  have impossible : (500 : Nat) = 0 := pair_zero _ _ h
  contradiction

end Obligations.Audit.BookEliminate
