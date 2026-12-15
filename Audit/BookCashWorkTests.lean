import Audit.BookCashBankRunTests
import Audit.BookCashDepositTests
import Audit.BookCashCoDebtorsTests
import Audit.BookCashClaimantsTests
import Audit.BookCashExchangeTests
import Audit.BookCashElectionTests
import Audit.BookCashWork

namespace Obligations.Audit.BookCashWorkTests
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
def issuer : PublicAct.Issuer String := ⟨.state,"орган","казна"⟩
def proof := evidence file true
def incident (role : BookWork.Engagement) : BookWork.Incident file :=
  ⟨"исполнитель",by decide,by decide,role,{wrongful := proof,inBusiness := proof,grade := some (⟨7,2⟩,.ordinaryNegligence)}⟩

theorem confirmed : BookWork.ready file "другая" issuer proof := by
  repeat' apply And.intro
  all_goals first | rfl | refine ⟨_,_,_,_,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem combined (i : BookWork.Incident file) :
    workLaw d cash a z days (reg 300) [] questions cuts sale (contest 300) receipt base request .sarbash2016 h capped j refusalCase closing indexed rates sample award0 partialPlan result debtors pool refund (lodged refund rfl) BookCashExchangeTests.terms BookReadings.sarbash file hearing award 14 completed issuer proof i 9
      (BookWork.result file "другая" i) (BookWork.liability file "другая" i) := by
  apply (work_exact d cash a z days (reg 300) [] questions cuts sale (contest 300) receipt base request .sarbash2016 h capped j refusalCase closing indexed rates sample award0 partialPlan result debtors pool refund (lodged refund rfl) BookCashExchangeTests.terms BookReadings.sarbash file hearing award 14 completed issuer proof i 9 _ _).mpr
  exact ⟨BookCashElectionTests.combined completed 14 (by decide),
    ⟨⟨by decide,by change 7 < 12; decide⟩,confirmed⟩,rfl,rfl⟩

example : ¬ BookWork.ready file "другая" issuer .pending := by
  intro valid
  cases BookWork.required _ _ _ _ valid
example : ¬ BookWork.ready file "другая" issuer (.decided true ⟨8,0⟩) := by
  intro valid
  have bad := BookWork.required _ _ _ _ valid
  contradiction

def view (i : BookWork.Incident file) :=
  let r := BookWork.result file "другая" i
  (r.claim.debtor,r.ground,BookWork.liability file "другая" i)
example : view {incident .employee with facts := {wrongful := proof,inBusiness := proof}} =
    ("Д",.employee,.unknown) := by rfl
example : view (incident .employee) = ("Д",.employee,.liable) := by rfl
example : view (incident .delegated) = ("Д",.entrusted,.liable) := by rfl
example : view (incident (.special "норма")) = ("исполнитель",.directByLaw "норма",.liable) := by rfl
example : view {incident .delegated with facts := {wrongful := .pending,inBusiness := proof}} =
    ("Д",.entrusted,.unknown) := by rfl
example : view {incident .employee with facts := {wrongful := evidence file false,inBusiness := proof}} =
    ("Д",.employee,.excused) := by rfl

theorem remaining_work :
    ∃ r legal, Consistency.Composition.Witness (AlternativePerformanceConsistency.model String)
      (BookWork.routeAt file "другая" issuer proof) (r,legal) ∧
      r.inKind = .ok 1 ∧ legal.status = .unaffected := by
  obtain ⟨_,r,legal,w,_,noBan,_⟩ := (combined (incident .delegated)).2.2.1
  have eq := w.1.1
  dsimp only at eq
  exact ⟨r,legal,w,by rw [eq]; rfl,noBan⟩

end Obligations.Audit.BookCashWorkTests
