import Audit.BookOrderFormCommonUnionCalendarFile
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
variable (courts : List (BookSanctions.Case String P)) (parts : I → File P)
  (req : I → Request P B) (early : Early) (xs : I → Loaded P B)
  (ids : List I) (cover : ∀ i, i ∈ ids)
local notation "sources" => fun i => rawFile courts (parts i)

theorem keep (cover : ∀ i, i ∈ ids) (i : I) :
    Includes (rawFile courts (parts i)) (assembleFiles courts parts ids) := by
  rw [assembled]
  have h := includes_all sources ids cover i
  exact ⟨h.payments,h.sales,h.banks,fun _ m => m,h.amounts⟩

theorem assemble_exact (cover : ∀ i, i ∈ ids) (own : original rows sources req early xs) :
    complete rows (assembleFiles courts parts ids) req early xs ↔ possible rows sources req early xs := by
  constructor
  · exact fun h => ⟨_,keep courts parts ids cover,h⟩
  intro h i
  rw [assembled]
  have ok := combine _ _ _ _ _ _ cover own ((criterion _ _ _ _ _ _ cover own).mp h)
  have old := (own i).2
  have fresh := (ok i).2
  exact transfer _ _ _ _ _ _ (own i)
    ⟨fresh.paymentIn,fresh.saleIn,fresh.bankIn,old.courtIn,fresh.amountIn⟩

theorem same_selected {X : Type} (ls rs : List X) (x y : X) (f : X → Bool)
    (inc : ∀ v ∈ ls, v ∈ rs)
    (a : Events.unique (ls.filter f) = some x) (b : Events.unique (rs.filter f) = some y) :
    x = y := by
  obtain ⟨m,h,_⟩ := selected _ _ _ a
  exact (selected _ _ _ b).2.2 x (inc x m) h

theorem unchangedIn (a b : Archive P) (inc : Includes a b) (r : Request P B) (x y : Loaded P B)
    (left : supported rows a r early x) (right : supported rows b r early y) : x = y := by
  obtain ⟨⟨_,⟨p,q,v,m,n,k,rfl⟩,g⟩,_⟩ := left
  obtain ⟨⟨_,⟨p',q',v',m',n',k',rfl⟩,g'⟩,_⟩ := right
  have ep := same_selected _ _ _ _ _ inc.payments m m'
  have eq := same_selected _ _ _ _ _ inc.courts n n'
  have ev := same_selected _ _ _ _ _ inc.banks k k'
  subst p'; subst q'; subst v'
  exact Option.some.inj (((load_exact ..).mpr ((grounds_exact ..).mpr g)).symm.trans
    ((load_exact ..).mpr ((grounds_exact ..).mpr g')))

end Calendar
end Union
end Common
end FromForm
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
