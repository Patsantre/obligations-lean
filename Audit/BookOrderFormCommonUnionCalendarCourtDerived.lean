import Audit.BookOrderFormCommonUnionCalendarCourtRecover
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I K : Type} [DecidableEq P]
namespace FromForm
variable {B : Type} [DecidableEq B] (z : Intake.Packet P B)
  (rows : List (Notice String)) (o : Order) (s : Summary String P)
open BookSuretyPayment
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
namespace Common
open Timeline Timeline.Slices Timeline.Slices.Vouchers
namespace Union
namespace Calendar
namespace Court
open Damages.DefaultInterest CurrencyClause
namespace Recovered
variable (courts : I → List (Certified P)) (parts : I → File P)
  (req : I → Request P B) (early : Early) (xs : I → Loaded P B)
  (ids : List I) (cover : ∀ i, i ∈ ids)
local notation "sources" => fun i => readFile (courts i) (parts i)

variable (positions : I → Position P) (extra : List (Offer P)) (face : DebtId → Nat)
  (docs : List (Voucher P))
local notation "derived" => flags (docs.map Voucher.ref)

theorem reconstruct (cover : ∀ i, i ∈ ids) (a : Archive P)
    (own : original rows sources req early xs)
    (ok : validIn rows req early xs ids positions extra face docs a) :
    original rows sources req derived xs ∧
    validIn rows req derived xs ids positions extra face docs a := by
  obtain ⟨all,pass⟩ := (valid_exact _ _ _ _ _ _ _ _ _ _ cover).mp ok
  obtain ⟨_,ds,built,_,fitsAll⟩ := ok
  let f : Policy P := fun _ => none
  have required := (fitsAll f).1.2.2.2.2.1
  have eq := determine ds f _ _ _ _ _ _ _ _ _ cover required
  have same (i : I) : agreeOn (debtOf (xs i).packet.p) early derived (xs i).summary.lots := by
    rw [← (built i).summary]
    exact eq i
  refine ⟨fun i => stillSupported rows early _ _ _ _ (own i) (same i),
    (valid_exact _ _ _ _ _ _ _ _ _ _ cover).mpr
      ⟨fun i => stillSupported rows early _ _ _ _ (all i) (same i),?_⟩⟩
  have e := keepVerify ds f (fun i => fields (xs i).packet) ids (fun i => (xs i).packet.deal)
    (fun i => (positions i).review) (fun i => (positions i).out) (fun i => (xs i).path)
    (fun i => (positions i).portionId) (fun i => (positions i).start) extra face early derived docs
    (filed_all _ _ _ _ _ _ built) cover required eq
  exact e.symm.trans pass

def automatic := Court.check rows courts parts req derived ids cover positions extra face docs

theorem automatic105 :
    automatic rows courts parts req ids cover positions extra face docs = some true ↔
      ∃ e ys, original rows sources req e ys ∧ ∃ a, (∀ i, Includes (readFile (courts i) (parts i)) a) ∧
        validIn rows req e ys ids positions extra face docs a := by
  rw [automatic,Court.check105]
  constructor
  · exact fun h => ⟨_,h⟩
  rintro ⟨e,ys,own,a,inc,h⟩
  obtain ⟨base,good⟩ := reconstruct rows courts parts req e ys ids positions extra face docs cover a own h
  exact ⟨ys,base,a,inc,good⟩

end Recovered
end Court
end Calendar
end Union
end Common
end FromForm
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
