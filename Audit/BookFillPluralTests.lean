import Audit.BookFillPluralScope
import Audit.BookCashClaimantsTests
namespace Obligations.Audit.BookFill.ChargeTests
open BookReadings BookCoDebtors BookLodging
open BookCashCoDebtorsTests (pair solid)
open BookCashClaimantsTests (creditors collect refund lodged)
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def secondBill : BookDeposit.Ledger String :=
  ⟨"Д","К","второй заказ",100,⟨4,0⟩,
    ⟨"предоплата","фонд 2","условие",30,20,
      {writing := some (⟨4,0⟩,.earnest)},[("указание",20)]⟩⟩

theorem separateBills :
    secondBill.contract ≠ invoice.contract ∧ secondBill.contract ≠ continued.id ∧
    BookDeposit.verify secondBill (externalRows invoice ++ [enteredIV.receipt,examined.receipt]) =
      some (BookDeposit.totals secondBill) := ⟨by decide,by decide,by rfl⟩

def partiesFacts (_ : String) : SeveralDebtors.ClaimFacts := ⟨True,True,False⟩

def co : Extension secondBill (BookDeposit.totals secondBill) 2 :=
  ⟨by decide,pair,0,rfl,rfl,PluralObligation.Division.equal 2 25,solid,0,40,
    fun i => SeveralDebtors.record partiesFacts (pair.member 1) .limitationPleaded (pair.member i),False⟩

def claimPool : Pool co 2 :=
  ⟨rfl,by decide,creditors,rfl,0,rfl,fun _ => 0,
    [⟨0,.received 4,true⟩,⟨1,.deemedDelivered 4,true⟩],
    0,"К",.authorized,10,by decide,by decide⟩

abbrev groupCase : GroupFile secondBill :=
  ⟨2,2,co,claimPool,.notary,collect,lodged collect rfl,⟨rfl,rfl,rfl,by decide⟩,
    partiesFacts,1,.limitationPleaded,fun _ => rfl,rfl,rfl⟩

theorem refund_blocks :
    BookLodging.post claimPool collect = some 0 ∧ BookLodging.post claimPool refund = some 10 ∧
    (lodged refund rfl).credited 5 ≠ BookCoDebtors.remaining co := ⟨by rfl,by rfl,by decide⟩

local notation "J" => groupBlock groupCase
local notation "I" => groupSource groupCase
local notation "T" => BookReadings.Terms.mk none IndependentGuarantee.AssignmentClause.prohibited

theorem readings (r : Profile) (y : Block.values J) (h : Block.solved T r J I y) :
    (y .deposit).income = (if r.legalIncome then none else some (.creditor,2)) ∧
    (incomeGap groupCase T r ↔ r.legalIncome = true) := by
  obtain ⟨income,gap⟩ := income_read groupCase T r y h
  constructor
  · rw [income]
    unfold incomeMode
    cases r.legalIncome <;> rfl
  rw [gap]
  exact ⟨fun h => h.2.1,fun h => ⟨rfl,h,fun e => by cases e.1⟩⟩

theorem shares_test (y : Block.values J) (h : Block.solved T sarbash J I y) :
    (y .joint).balance = 10 ∧ PluralObligation.sumMembers 2 (y .shares) = 25 ∧
    (y .deposit).credited = 10 ∧ (y .recourse).externalBalance = 0 ∧
    (y .recourse).internalBalance 1 = some 25 ∧
    (y .joint).passes 0 10 ∧ ¬ (y .joint).passes 1 10 := by
  obtain ⟨joint,shares,_,_,deposit⟩ := group_read groupCase T sarbash y h
  obtain ⟨_,_,_,_,_,zero,_,each,_⟩ := shared_balance groupCase T sarbash y h
  refine ⟨joint,shares,deposit,zero,(each 1).trans rfl,?_,?_⟩
  · apply ((h .joint).1.2.2 0 10).mpr
    rw [joint]
    exact ⟨by decide,by decide,id,trivial,fun e => e.2⟩
  intro pass
  exact ((h .joint).1.2.2 1 10 |>.mp pass).2.2.2.2 ⟨trivial,trivial⟩

end Obligations.Audit.BookFill.ChargeTests
