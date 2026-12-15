import Audit.BookPauseCutsComplete
import Audit.BookRecourseTests
namespace Obligations.Audit.BookCloseCuts
open IndependentGuarantee IndependentGuarantee.Variation IndependentGuarantee.Termination
open BookPauseCuts BookReviewCuts

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option quotPrecheck false

def mandate (a : Nat) : Recourse Nat Nat :=
  {demands := [⟨(letter (some true) true 32).demandAt ⟨30,5⟩,5⟩],
   permissions := if a = 0 then [] else [⟨100,17,2,1,⟨41,1⟩,⟨42,0⟩,a⟩]}

def ordered (n : Nat) : Variation.File Nat Nat := {paid n with withinDay := fun _ => some 1}

def recoveryOf (f : Variation.File Nat Nat) (a : Nat) :=
  (f.recovery (mandate a) later).map fun r => (r.regular,r.bySeparatePermission,r.byAgreement)

def closedAt (f : Variation.File Nat Nat) (t : Moment) :=
  (position f 17 t).map fun p => (p.guarantee.newDemands,p.guarantee.first,p.outstanding)

def ended : Fact := ⟨.statutory .expired,.exact ⟨31,0⟩⟩

def disputed : Variation.File Nat Nat :=
  {excluded with caseData := {excluded.caseData with receipts := [cash 17]},withinDay := fun _ => some 1}

def checkedBalance {K P : Type} [DecidableEq K] [DecidableEq P]
    (f : Variation.File K P) (id : K) (t : Moment) :=
  (reconciled f id [] t).map fun report => report.bind Prod.snd

theorem closing :
    closedAt normal now = .ok (.closed,[ended],some claim) ∧
    closedAt (paid 9) later = .ok (.closed,[ended],some ⟨2,3,.perform ⟨.money 7,8⟩⟩) ∧
    closedAt (paid 17) later = .ok (.closed,[ended],none) ∧
    closedAt (paid 18) later = .ok (.closed,[ended],none) :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem payments :
    recoveryOf (paid 17) 0 = .ok (17,0,0) ∧
    recoveryOf (ordered 9) 0 = .ok (9,0,0) ∧
    recoveryOf (ordered 18) 0 = .ok (17,0,0) ∧
    recoveryOf (ordered 18) 17 = .ok (17,0,0) ∧
    recoveryOf (ordered 18) 18 = .ok (17,1,0) ∧
    recoveryOf (paid 18) 18 = .error .orderOfPayment :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem mismatch :
    closedAt excluded now = .ok (.closed,[ended],some claim) ∧
    checkedBalance excluded 17 now = .ok none ∧
    checkedBalance normal 17 now = .ok (some claim) ∧
    recoveryOf disputed 0 = .ok (17,0,0) := ⟨rfl,rfl,rfl,rfl⟩

end Obligations.Audit.BookCloseCuts
