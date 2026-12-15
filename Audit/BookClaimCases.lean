import Audit.BookClaimBank
namespace Obligations.Audit.BookClaimCases
open BookClaimOpening BookClaimPosting BookClaimReview
open BookUnified (ledger105)
open BookSameData (bill)
open BookEditionsTests (points)
open ClaimTransfer.Statutory (Evidence)
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def yes := Evidence.decided true ⟨9,0⟩
def no := Evidence.decided false ⟨9,0⟩
def award (rival : Evidence) : BookReward.File String :=
  ⟨ledger105.debt,ledger105.principal,100,⟨5,0⟩,⟨8,0⟩,yes,
    fun p => if p = ledger105.beneficiary then yes else rival⟩
def candidate (k : BookReward.Kind) (rival : Evidence) (d : String) : File :=
  .single (award rival) k d [ledger105.beneficiary,"второй"] ledger105.beneficiary
def sale : File :=
  .sale ⟨ledger105.beneficiary,ledger105.principal,"книга",100⟩ ledger105.debt "цена" ⟨7,0⟩ yes yes

def first : Slip := ⟨BookPointLinks.sample 1 190 11 11,["остаток"]⟩
def second : Slip := ⟨BookPointLinks.sample 2 100 12 12,["остаток","награда"]⟩
def base : Bundle :=
  ⟨[candidate .reward no "награда",candidate .expenses no "расходы",sale],
    [first,second],⟨16,0⟩,"остаток",[]⟩
def primaryLimit : Limit := ⟨key base,290,290⟩
def rewardLimit : Limit := ⟨target second.transfer "награда",100,100⟩
def allocate (qs : List Limit) := {base with limits := qs}

theorem outcomes :
    review base = some (true,true) ∧
    review (allocate [primaryLimit]) = some (false,true) ∧
    review (allocate [rewardLimit]) = some (true,false) ∧
    review (allocate [primaryLimit,rewardLimit]) = some (false,false) ∧
    review {base with files := [candidate .reward .pending "награда"]} = none ∧
    review {base with files := [candidate .reward no "награда",candidate .expenses no "награда"]} = none :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem coarse :
    BookPointLinks.review ledger105 base.seen (base.transfers.map Slip.transfer) = some (some true) := rfl

def gives (qs : List Limit) (v : Bool) := BookClaimBank.joint (allocate qs) v bill [] points

theorem witness105 : gives [] true ∧ gives [] false ∧
    gives [primaryLimit] true ∧ gives [rewardLimit] false ∧
    ¬ ∃ v, gives [primaryLimit,rewardLimit] v := by
  refine ⟨(BookClaimBank.decision105 ..).mpr rfl,(BookClaimBank.decision105 ..).mpr rfl,
    (BookClaimBank.decision105 ..).mpr rfl,(BookClaimBank.decision105 ..).mpr rfl,?_⟩
  rintro ⟨v,h⟩
  have e := (BookClaimBank.decision105 (allocate [primaryLimit,rewardLimit]) v).mp h
  cases v <;> exact Bool.false_ne_true e

end Obligations.Audit.BookClaimCases
