import Audit.BookCashBankRunTests
import Audit.BookCashDepositTests
import Audit.BookCashCoDebtorsTests
import Audit.BookCashClaimants

namespace Obligations.Audit.BookCashClaimantsTests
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

def debtors := extension solid 40
def creditors : PluralObligation.Parties String 2 :=
  ⟨by decide,fun i => if i = 0 then "К" else "сокредитор",by decide,"Д",by decide⟩

def pool : Pool debtors 2 :=
  ⟨rfl,by decide,creditors,rfl,0,rfl,fun _ => 0,
    [⟨0,.received 4,true⟩,⟨1,.deemedDelivered 4,true⟩],
    0,"К",.authorized,10,by decide,by decide⟩

def held : Instruction .notary :=
  ⟨.book2016,.legal {cannotPerformBecauseOfFactsBelow := true,obviouslyUncertainCreditor := true},
   10,[(4,.notifyCreditor)],2,.sarbashProposal,5⟩
def refund : Instruction .notary := {held with rows := [(4,.creditorAsks),(5,.debtorAsks),(5,.refundDebtor)]}
def collect : Instruction .notary := {held with rows := [(4,.creditorAsks),(5,.payCreditor)]}
def later : Instruction .notary := {collect with edition := .sinceJune2018,reading := .legalRule}
def lodged (i : Instruction .notary) (yes : (submit 4 i).isSome = true) :=
  (submit 4 i).get yes

def joint (i : Instruction .notary) (yes : (submit 4 i).isSome = true) (b : Nat) :=
  lodgedLaw d cash a z days (reg 300) [] questions cuts sale (contest 300) receipt base request .sarbash2016 h capped j refusalCase closing indexed rates sample award0 partialPlan result debtors pool i (lodged i yes) b

theorem combined : joint held rfl 0 :=
  (lodged_exact d cash a z days (reg 300) [] questions cuts sale (contest 300) receipt base request .sarbash2016 h capped j refusalCase closing indexed rates sample award0 partialPlan result debtors pool held (lodged held rfl) 0).mpr
    ⟨prior,⟨rfl,rfl,rfl,by decide⟩,rfl⟩
theorem restored : joint refund rfl 10 :=
  (lodged_exact d cash a z days (reg 300) [] questions cuts sale (contest 300) receipt base request .sarbash2016 h capped j refusalCase closing indexed rates sample award0 partialPlan result debtors pool refund (lodged refund rfl) 10).mpr
    ⟨prior,⟨rfl,rfl,rfl,by decide⟩,rfl⟩
theorem delivered : joint collect rfl 0 :=
  (lodged_exact d cash a z days (reg 300) [] questions cuts sale (contest 300) receipt base request .sarbash2016 h capped j refusalCase closing indexed rates sample award0 partialPlan result debtors pool collect (lodged collect rfl) 0).mpr
    ⟨prior,⟨rfl,rfl,rfl,by decide⟩,rfl⟩

example : answer pool = .error .competingDemands := by rfl
example : answer {pool with deferred := fun i => if i = 1 then 5 else 0} = .ok 0 := by rfl
example : answer {pool with notices := [],actual := "чужой",authority := .unauthorized} =
    .error .unauthorized := by rfl
example : answer {pool with notices := [⟨1,.received 4,true⟩]} = .error .anotherClaimant := by rfl
example : submit (v := .notary) 4 {held with basis := .legal {}} = none := by rfl
example : submit (v := .notary) 4 {refund with edition := .sinceJune2018} = none := by rfl
example : submit (v := .notary) 4 {collect with rows := collect.rows ++ [(5,.refundDebtor)]} = none := by rfl
example : submit (v := .notary) 4 {held with rows := [(5,.notifyCreditor),(4,.creditorAsks)]} = none := by rfl
example : (lodged refund rfl).credited 4 = 10 := by rfl
example : (lodged refund rfl).credited 5 = 0 := by rfl
example : (lodged refund rfl).incomePaidTo 5 2 .sarbashProposal = some (.debtor,2) := by rfl
example : (lodged collect rfl).incomePaidTo 5 2 .sarbashProposal = some (.creditor,2) := by rfl
example : (lodged collect rfl).incomePaidTo 5 2 .legalRule = none := by rfl
example : (lodged later rfl).incomePaidTo 5 2 .legalRule = some (.creditor,2) := by rfl

example : post pool held = some 0 := by rfl
example : post pool refund = some 10 := by rfl
example : post pool later = some 0 := by rfl
example : post (v := .notary) pool {held with amount := 11} = none := by rfl
example : post (v := .notary) pool {collect with asOf := 4} = none := by rfl
example : post {pool with notices := []} held = none := by rfl

end Obligations.Audit.BookCashClaimantsTests
