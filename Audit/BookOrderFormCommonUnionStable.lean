import Audit.BookOrderFormCommonUnionDecision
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
variable (core : Archive P) (parts : I → Fragment P) (req : I → Request P B)
  (early : Early) (xs : I → Loaded P B) (ids : List I) (cover : ∀ i, i ∈ ids)
local notation "pieces" => fun i => install core (parts i)

variable (positions : I → Position P) (extra : List (Offer P)) (face : DebtId → Nat)
  (docs : List (Voucher P)) (ar other : Archive P)

theorem parse_supported (i : I) (h : supported rows ar (req i) early (xs i)) :
    parse ar.journal rows (fields (xs i).packet) =
      some ⟨(xs i).packet.p,(xs i).summary,proceeds (xs i).packet (timing (xs i).packet early) (xs i).summary⟩ := by
  obtain ⟨⟨form,_,g⟩,src⟩ := h
  apply (parse_exact ..).mpr
  refine ⟨src.paymentIn,(calculate_exact ..).mpr g.2.1.2.2.2.2.1,?_⟩
  exact src.saleIn.trans (congrArg some (row_eq (fields (xs i).packet) id (xs i).packet.p (xs i).summary (timing (xs i).packet early)))

theorem stable (h : complete rows ar req early xs) (k : complete rows other req early xs) :
    Common.evaluate rows ar early xs ids positions extra face docs =
    Common.evaluate rows other early xs ids positions extra face docs := by
  let vs := fun i => fields (xs i).packet
  have eq (i : I) : parse ar.journal rows (vs i) = parse other.journal rows (vs i) :=
    (parse_supported _ _ _ _ _ _ (h i)).trans (parse_supported _ _ _ _ _ _ (k i)).symm
  have entries : entry ar.journal rows vs = entry other.journal rows vs := by
    funext i; rw [entry,entry,eq]
  have observed : observedAt ar.journal rows vs (reference ∘ vs) =
      observedAt other.journal rows vs (reference ∘ vs) := by
    funext i; simp only [observedAt,details,readAt,eq]
  unfold Common.evaluate
  simp only [vs] at entries observed eq
  simp only [Vouchers.verify,Vouchers.audit,Slices.close,checkLedger,auditUnits,
    Rival.crossCheck,Rival.auditPath,Rival.check,Rival.linkRow,Rival.checkRow,
    Portfolio.fullCheck,orderedAudit,OrderAudit.ready,mutually,observed,entries,
    Vouchers.read,admits,forced,eq]

end Union
end Common
end FromForm
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
