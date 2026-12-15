import Audit.BookAwardComplete
import Audit.BookCessionRiskTests
namespace Obligations.Audit.BookSeller
open Surety BookFill BookFill.ChargeTests ClaimTransfer Warranty BookEarlySale
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000

abbrev Sale := Bargain.Book String String Unit
abbrev FileCase := Warranty.Case String String Unit
abbrev Decision := Warranty.Review String

def offer (d : Distribution) (i : Fin 2) : Sale :=
  (noticedRace d).offers.get ⟨i.val,i.isLt⟩

def priceReceipt : Entry String (Bargain.PriceReceipt String String Unit) :=
  ⟨enteredIV.rival,"цена Ф",⟨5,5⟩,⟨enteredIV.rival,"Ф","П",(),400,false⟩⟩

def contract (d : Distribution) (i : Fin 2) (paid : Bool) : Sale :=
  let b := offer d i
  {b with
    history := (noticedRace d).history
    facts := {b.facts with payments := if i = 1 && paid then [priceReceipt] else b.facts.payments}}

def inspectSale (d : Distribution) (i : Fin 2) (paid : Bool) (promised : Option Nat) : FileCase :=
  let b := contract d i paid
  {book := b,deal := b.contract.id,version := b.contract.version,right := (noticedRace d).right.claim.id,
   inventoryThrough := endDate,promisedUnits := promised,rivals := [contract d (if i = 0 then 1 else 0) paid]}

def clean : Decision := ⟨.reviewed,[],[]⟩
def short : Decision := ⟨.reviewed,[(.insufficient,provedIV.effective)],[]⟩
def defect : Reason String := .assignedEarlier provedIV.deal
def second : Decision := ⟨.reviewed,[(defect,enteredIV.third.acquired)],[]⟩

def rulingAt (d : Distribution) (i : Fin 2) (paid : Bool) (promised : Option Nat) :=
  (inspectSale d i paid promised).review endDate endDate

def checkSale (n : Nat) :=
  let d := sample n
  let judge := fun (i : Fin 2) (paid : Bool) (p : Option Nat) (expected : Decision) =>
    (rulingAt d i paid p).toOption == some expected
  judge 0 false none clean && judge 0 false (some 600) (if n < 600 then short else clean) &&
    judge 0 false (some n) clean && judge 0 false (some (n+1)) short &&
    judge 1 false none second && judge 1 true none second && judge 0 true none clean

end Obligations.Audit.BookSeller
