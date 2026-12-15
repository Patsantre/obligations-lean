import Audit.BookReliefModel
import Audit.BookCashRelief
import Audit.BookCashScopeTests
namespace Obligations.Audit.BookCashReliefTests
open BookCash BookCashTests BookCashRaceTests BookCashEstateTests BookCashBondTests
open BookCashClosingTests (base closing)
open BookCashCloseTests (sample)
open BookCashSaleTests (sale)
open BookCashContractTests (j ready)
open BookCashOffsetTests (request)
open IndependentGuarantee BookBank BookCashBankTests

open BookCashCoDebtorsTests (partialPlan result extension solid prior)
open Deposit BookLodging
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

open BookCashClaimantsTests (pool debtors held refund lodged)


open BookCashElectionTests (file hearing award completed)
open BookWork (evidence)

open BookCashWorkTests (incident issuer proof)

open BookCashRemediesTests (quote)

open BookCashCollectionTests (flow)
open BookExit

open BookCashExitTests (account consent linked)
open PersonalLiquidationConsistency (Sequence)

open BookRelief

def cashRequest : ChoiceTiming.Event (Content BookElection.Act) :=
  ⟨.notice .creditor (.received 7),(BookElection.pair file).main⟩

def competing (known : Bool) : Journal file :=
  ⟨[cashRequest,BookReview.request file],known⟩

def credit : Credit file := ⟨9,by decide,4,.credited (by decide)⟩

theorem candidates :
    candidate file (competing false) .cash ∧ candidate file (competing false) .work ∧
    candidate file (competing true) .cash ∧ ¬candidate file (competing true) .work := by
  unfold candidate
  decide

def six : Observation := ⟨10,fun v => v.money = 6⟩
def nine : Observation := ⟨14,fun v => v.penalty = 9⟩
def observed (o : Observation) := o = six ∨ o = nine

theorem mixed :
    (∀ o, observed o → ∃ s, fits file (competing false) credit hearing award s o) ∧
    ¬ shared file (competing false) credit hearing award observed := by
  constructor
  · rintro o (rfl|rfl)
    · exact ⟨.cash,(fits_exact ..).mpr ⟨by decide,candidates.1,rfl⟩⟩
    · exact ⟨.work,(fits_exact ..).mpr ⟨by decide,candidates.2.1,rfl⟩⟩
  · rintro ⟨s,_,all⟩
    cases s
    · have bad : 0 = 9 := ((fits_exact ..).mp (all nine (.inr rfl))).2.2
      contradiction
    · have bad : 0 = 6 := ((fits_exact ..).mp (all six (.inl rfl))).2.2
      contradiction

theorem complete_case (part objected intact yes : Bool) (seq : Sequence)
    (certain : Bool) (amount : Nat) (known : Bool) (v : State) :
    reviewedScenarios d cash a z days (reg 300) [] questions cuts sale (contest 300) receipt base request .sarbash2016 h capped j refusalCase closing indexed rates sample award0 partialPlan result debtors pool refund (lodged refund rfl) BookCashExchangeTests.terms BookReadings.sarbash file hearing award 14 completed issuer proof (incident .delegated) 9 (BookWork.result file "другая" (incident .delegated)) true quote false 11 23 .expense (flow 4) 4 5 4 2 (by decide) (by decide) part objected intact (consent yes)
      (if part then 2 else 0) (if objected then 5 else if intact then 2 else 5) yes seq certain amount (competing known) credit v ↔
      (2 ≤ amount ∧ amount ≤ (if certain then 2 else 5)) ∧ known = false ∧ v = ⟨0,false,9⟩ := by
  rw [reviewed_exact,BookCashScopeTests.scenarios]
  have work : candidate file (competing known) .work ↔ known = false := by
    cases known
    · exact ⟨fun _ => rfl,fun _ => candidates.2.1⟩
    · exact ⟨fun w => False.elim (candidates.2.2.2 w),fun h => by contradiction⟩
  rw [work]
  rfl

example : state file credit hearing award .cash 8 = ⟨10,false,0⟩ := rfl
example : state file credit hearing award .cash 10 = ⟨6,false,0⟩ := rfl
example : state file credit hearing award .work 10 = ⟨0,true,3⟩ := rfl
example : state file credit hearing award .work 14 = ⟨0,false,9⟩ := rfl

def docket (known : Bool) : Consistency.Assessment (Inputs file) Unit :=
  ⟨⟨competing known,credit,hearing,award⟩,⟨14,0⟩,⟨14,0⟩,()⟩

theorem admissible (known : Bool) : (model file).admissible (docket known) := by
  refine ⟨rfl,show 8 ≤ 14 by decide,(first_iff ..).mp ⟨.cash,?_⟩⟩
  cases known
  · exact candidates.1
  · exact candidates.2.2.1

theorem open_at_ten : (model file).gap (docket false) 10 := by
  refine ⟨show 8 ≤ 10 by decide,show 10 ≤ 14 by decide,.cash,.work,candidates.1,candidates.2.1,?_⟩
  exact show (⟨6,false,0⟩ : State) ≠ ⟨0,true,3⟩ by decide

theorem known_paths (b : Branch) (path : Nat → State) :
    Consistency.Composition.Witness (model file) (docket true) (b,path) ↔
      b = .cash ∧ ∀ d, 8 ≤ d → d ≤ 14 → path d = state file credit hearing award .cash d := by
  rw [exact_paths file (docket true) (admissible true).2.1]
  constructor
  · rintro ⟨ok,eq⟩
    have same := ordered_unique file (competing true) rfl b .cash ok candidates.2.2.1
    subst b
    exact ⟨rfl,eq⟩
  · rintro ⟨rfl,eq⟩
    exact ⟨candidates.2.2.1,eq⟩

end Obligations.Audit.BookCashReliefTests
