import Audit.SettlementSecurity
import Audit.SettlementBookTests

namespace Obligations.Audit.SettlementSecurityTests
open Consistency Composition SettlementBook SettlementPaths SettlementSecurity
open SettlementBookTests (Claim all roster)
open PaymentSuretyBook (exampleAt)

def day7 := exampleAt none
def day8 := {day7 with cut := ⟨8,0⟩, knownThrough := ⟨8,0⟩}
def pleaded := exampleAt (some {secured := 1,personalLimitation := .expiryPleadedBySurety})

def bounds (limit : Nat) : SuretyConsistency.FilingBounds := ⟨limit,4,6,1⟩
def data (limit : Nat) : Claim → SettlementReview.Record
  | .filing => .filed (bounds limit)
  | j => SettlementBookTests.records j

def sums (choice : Nat) : Claim → Option Nat
  | .filing => some choice
  | j => SettlementBookTests.amounts none 50 j

def rows := (⟨Claim.filing,5,7⟩ : Entry Claim) :: SettlementBookTests.book

def run (limit choice : Nat) (a : Assessment (PaymentSuretyBook.History Nat String) Unit) :=
  checkSelected (data limit) all rows (sums choice) .filing a

set_option maxRecDepth 8192 in
theorem tests :
    cash rows .filing = 10 ∧ bank rows = 24 ∧
    assess day7 = .limit 10 ∧ assess day8 = .limit 0 ∧ assess pleaded = .limit 0 ∧
    run 10 4 day7 = true ∧ run 10 7 day7 = true ∧ run 10 8 day7 = false ∧
    audit (data 10) all rows (sums 7) (date day8) = true ∧
    run 10 7 day8 = false ∧ run 0 0 day8 = true ∧
    run 10 7 pleaded = false ∧ run 0 0 pleaded = true ∧
    checkSelected (data 10) all SettlementBookTests.collision (sums 7) .filing day7 = false ∧
    checkSelected (data 10) all rows (sums 7) .loss day7 = false :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def joined (limit choice : Nat) :=
  linked (data limit) all rows (sums choice) .filing (bounds limit) Nat String

theorem verified (limit choice : Nat) (a) (test : run limit choice a = true) :
    ∃ loan out, Witness (joined limit choice) a (loan,out) ∧
      (out Claim.filing).1 = result choice 10 := by
  obtain ⟨valid,⟨loan,out⟩,w⟩ :=
    (checkLinked_iff (data limit) all rows (sums choice) .filing (bounds limit) a roster rfl).mp test
  obtain ⟨d,e,_,line,_⟩ := credit _ _ _ _ _ _ _ _ roster valid.2 out w
  have eq : choice = d := Option.some.inj e
  exact ⟨loan,out,w,eq.symm ▸ line⟩

set_option maxRecDepth 8192 in
theorem allocation :
    (∃ loan out, Witness (joined 10 7) day7 (loan,out) ∧
      (out Claim.filing).1 .credited = some 7 ∧ (out Claim.filing).1 .excess = some 3) ∧
    (∃ loan out, Witness (joined 0 0) day8 (loan,out) ∧
      (out Claim.filing).1 .credited = some 0 ∧ (out Claim.filing).1 .excess = some 10) := by
  obtain ⟨x,o,w,line⟩ := verified 10 7 day7 rfl
  obtain ⟨y,p,v,zero⟩ := verified 0 0 day8 rfl
  exact ⟨⟨x,o,w,congrFun line .credited,congrFun line .excess⟩,
    ⟨y,p,v,congrFun zero .credited,congrFun zero .excess⟩⟩

/-- Изменение выбранной суммы при старом пределе не устраняет конфликт. -/
theorem stale (n : Claim → Option Nat) :
    ¬ ∃ out, Witness (linked (data 10) all rows n .filing (bounds 10) Nat String) day8 out := by
  obtain ⟨_,loan,w,zero⟩ := (assess_iff day8 0).mp tests.2.2.2.1
  rintro ⟨⟨other,o⟩,joined⟩
  obtain ⟨u,_,_,cap⟩ := (Composition.witness_iff ..).mp joined
  have eq : other = loan := PaymentSuretyBook.possible_unique (a := day8) u.1 w.1
  change other.collection = .ok 10 at cap
  rw [eq,zero] at cap
  exact (by decide : (0 : Nat) ≠ 10) (Except.ok.inj cap)

end Obligations.Audit.SettlementSecurityTests
