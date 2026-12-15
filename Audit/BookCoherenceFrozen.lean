import Audit.BookCoherenceExact
namespace Obligations.Audit.BookFill.Identity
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

def frozen105 := BookCoherence.uniform R PlanD (fun _ _ => ()) r ScopeD
def responsive105 := BookCoherence.uniform R PlanD (byDocket d) r ScopeD

theorem frozen_exact : frozen105 d ↔ ∀ xs, (L) xs = 0 := by
  unfold frozen105
  rw [archive_exact105]
  constructor
  · intro test xs
    have le := test xs [] (.direct (.inl rfl))
    have zero : hi d.amount (summaryOf d.out d.cut d.day []) = 0 := by
      change min d.amount 0 = 0
      omega
    exact Nat.eq_zero_of_le_zero (zero ▸ le)
  intro h xs ys _
  exact Nat.le_trans (Nat.le_of_eq (h xs)) (Nat.zero_le _)

end Obligations.Audit.BookFill.Identity

namespace Obligations.Audit.BookFill.ChargeTests
open Identity
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

theorem variable_archive (n : Int) (hn : 0 ≤ n ∧ n ≤ 30) :
    responsive105 (instanceAtDate n hn false) ∧ ¬ frozen105 (instanceAtDate n hn false) := by
  refine ⟨one_archive105 _,?_⟩
  intro h
  have bad : (500 : Nat) = 0 := (frozen_exact _).mp h [later]
  contradiction

end Obligations.Audit.BookFill.ChargeTests
