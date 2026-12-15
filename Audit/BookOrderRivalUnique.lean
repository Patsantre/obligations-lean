import Audit.BookOrderRivalRecords
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I K : Type} [DecidableEq P]
namespace Timeline
namespace Rival
open ClaimTransfer.Priority
variable {a : Archive P} {rows : List (Notice String)}
variable (ds : I → Draft a rows) (policy : Policy P)
    (vs : I → Input P) (ids : List I)
variable (gs : I → DealFacts String P) (reviews : I → BookFill.Review P)
  (outs : I → Report P)
variable (paths : I → DebtPath P) (portionId : I → String)


theorem one_winner (ok : common vs ids gs reviews outs portionId)
    (i j : I) (hi : i ∈ ids) (hj : j ∈ ids)
    (d : (vs i).debt = (vs j).debt) (p : portionId i = portionId j) :
    (outs i).risk.earlier = (outs j).risk.earlier := by
  apply Table.single _ ok.1 (List.mem_map.mpr ⟨i,hi,rfl⟩)
  exact List.mem_map.mpr ⟨j,hj,by simp [d,p]⟩

theorem one_report (ok : common vs ids gs reviews outs portionId)
    (i j : I) (hi : i ∈ ids) (hj : j ∈ ids)
    (d : (vs i).debt = (vs j).debt) (e : (reviews i).receipt = (reviews j).receipt)
    (cut : (vs i).cut = (vs j).cut) : outs i = outs j := by
  apply Table.single _ ok.2.2.2 (List.mem_map.mpr ⟨i,hi,rfl⟩)
  exact List.mem_map.mpr ⟨j,hj,by simp [d,e,cut]⟩

theorem different_receipts (ok : common vs ids gs reviews outs portionId)
    (i j : I) (hi : i ∈ ids) (hj : j ∈ ids)
    (d : (vs i).debt = (vs j).debt) : (gs i).receipt ≠ (reviews j).receipt := by
  intro eq
  have a : (((vs i).debt,(gs i).receipt),(portionId i,(gs i).received,none,(gs i).payment)) ∈
      wires vs ids gs reviews portionId :=
    (Composition.member_bind ..).mpr ⟨i,hi,.head _⟩
  rw [d,eq] at a
  have b : (((vs j).debt,(reviews j).receipt),(portionId j,(gs j).paidOn,
      some (gs j).third.purchaser,(gs j).toRival)) ∈ wires vs ids gs reviews portionId :=
    (Composition.member_bind ..).mpr ⟨j,hj,.tail _ (.head _)⟩
  have bad := Table.single _ ok.2.2.1 a b
  simp at bad
end Rival
end Timeline
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
