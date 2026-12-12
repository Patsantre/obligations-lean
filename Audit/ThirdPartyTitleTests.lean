import Audit.ThirdPartyFormer
import Audit.ThirdPartyTitle
import Audit.ThirdPartyBookTests

namespace Obligations.Audit.ThirdPartyTitleTests
open ThirdPartyBookTests ThirdPartyReceipt ThirdPartyTitle ClaimTransferConsistency

def balances (xs : List (Bool × Nat)) :=
  ((ledger (file 11)).atTime (effective (file 11))).toOption.map fun a =>
    let b := credited a xs
    (b.holder,b.holderBalance,b.retained,b.discharged,b.otherUnapplied)

theorem initial_split :
    balances [] = some ("плательщик",5500,6500,0,0) := by rfl

theorem overpaid :
    balances [(false,6000),(true,1500)] = some ("плательщик",0,5000,7000,500) ∧
    balances [(true,7000),(false,1500)] = some ("плательщик",4000,0,8000,500) := by
  constructor <;> rfl

theorem no_title :
    ¬ (activates (file 10) ∧ 0 < principalPaid (file 10)) ∧
    ¬ (activates (file 11 .agreedGift) ∧ 0 < principalPaid (file 11 .agreedGift)) ∧
    ¬ (activates (file 11 .dischargesOwnDebt) ∧ 0 < principalPaid (file 11 .dischargesOwnDebt)) := by
  rw [← positive_iff,← positive_iff,← positive_iff]
  exact ⟨Nat.lt_irrefl 0,Nat.lt_irrefl 0,Nat.lt_irrefl 0⟩

open ClaimTransfer FormerCreditorPayment ThirdPartyFormer

def letter (delivery : IndependentGuarantee.Presentation.Delivery) : Notice Nat String :=
  {deal := 33,right := 1,sender := "продавец",addressedTo := "покупатель",
   namedCreditor := "плательщик",identifiesScope := true,form := .signedPaper,
   sent := ⟨11,1⟩,delivery}

def follow (delivery : IndependentGuarantee.Presentation.Delivery) (n : Nat) :=
  let book := notified (file 11) [letter delivery] []
  let row : Entry Nat (Posting Nat String Unit) := ⟨1,40,⟨13,0⟩,
    .payAllocated ⟨"покупатель","продавец",(),4000,false⟩ 0⟩
  let start := (ledger (file 11)).atTime (effective (file 11))
  ((start.bind fun a => book.post a row).bind fun mid =>
    remit book 40 mid [⟨41,⟨14,0⟩,1000⟩,⟨42,⟨15,0⟩,n⟩]).map fun last =>
      (last.remaining,last.retained,last.receivedBy "плательщик")

theorem partial_forward :
    follow .notDelivered 500 = .ok (8000,6500,1500) ∧
    follow (.received ⟨12,0⟩) 500 = .ok (10500,6500,1500) ∧
    follow .unproved 500 = .error .noticeEvidence := by
  exact ⟨rfl,rfl,rfl⟩

theorem full_forward :
    follow .notDelivered 3000 = .ok (8000,6500,4000) ∧
    follow (.received ⟨12,0⟩) 3000 = .ok (8000,6500,4000) := by
  exact ⟨rfl,rfl⟩

end Obligations.Audit.ThirdPartyTitleTests
