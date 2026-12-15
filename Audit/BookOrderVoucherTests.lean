import Audit.BookOrderVoucherJoint
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I K : Type} [DecidableEq P]
namespace Timeline
namespace Slices.Vouchers
open Subsidiary (Portion)

open ChargeTests BookSanctionTests
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

def flag : Early := fun _ id => id == 2

def lotARecord : Voucher String :=
  ⟨⟨(OrderAudit.raw.debt,.inl 1),⟨5,0⟩,false,.lot,300,0,none⟩,[]⟩
def lotBRecord : Voucher String :=
  ⟨⟨(OrderAudit.raw.debt,.inl 2),⟨5,1⟩,true,.lot,900,200,none⟩,[⟨0,200⟩]⟩
def previous : Voucher String :=
  ⟨⟨(OrderAudit.raw.debt,.inr "платёж цеденту"),⟨5,2⟩,false,.seller "П",100,100,
    some ⟨200,800⟩⟩,[⟨200,300⟩]⟩
def subsequent : Voucher String :=
  ⟨⟨(OrderAudit.raw.debt,.inr "платёж Ф"),⟨6,2⟩,false,.other "Ф",150,150,
    some ⟨200,800⟩⟩,[⟨300,450⟩]⟩

def standard := [lotARecord,lotBRecord,previous,subsequent]
def swapped := [lotARecord,lotBRecord,{previous with spans := subsequent.spans},
  {subsequent with spans := previous.spans}]

variable (delta : Observed) (f : Policy String)
local notation "J" => Archive.journal (eventFile policy delta true true)
local notation "DS" => sample delta true true
local notation "EX" => also (Moment.mk 5 3)

def check (docs : List (Voucher String)) :=
  audit J (receipts true) one [()] (fun _ => enteredIV)
    (fun _ => Rival.proofAt 150) (fun _ => Rival.report 150) (fun _ => continued)
    (fun _ => "доля 600") (fun _ => 200) EX (fun _ => 1000) flag docs

theorem accepted : check delta standard = some true := by rfl

theorem verified : documented DS f one [()] (fun _ => enteredIV)
    (fun _ => Rival.proofAt 150) (fun _ => Rival.report 150) (fun _ => continued)
    (fun _ => "доля 600") (fun _ => 200) EX (fun _ => 1000) flag standard :=
  (documents105 _ _ _ _ _ _ _ _ _ _ _ _ _ _ (sample_filed delta true true f)
    (by intro i; cases i; simp) (by intro i; cases i; rfl)
    (Rival.aligned_example delta f)).mp (accepted delta)

theorem swap_missed : Slices.run delta 150 (ledger swapped) = some true := by rfl

theorem swap_rejected : check delta swapped = some false := by rfl

end Slices.Vouchers
end Timeline
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
