import Audit.BookOrderFormCommonRun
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
variable (ar : Archive P) (req : I → Request P B) (early : Early)
  (xs : I → Loaded P B) (ds : I → Draft ar rows)

variable (ids : List I) (cover : ∀ i, i ∈ ids) (positions : I → Position P)
  (extra : List (Offer P)) (face : DebtId → Nat) (docs : List (Voucher P))
  (policy : Policy P)

open Vouchers.Distribution
variable (rs : List (Vouchers.Record P)) (debt : DebtId) (time : Moment) (area : Subsidiary.Portion)

def answers :=
  (gather rows ar req early ids cover).map fun ys =>
    amounts (solutions face rs (evaluate rows ar early ys ids positions extra face)) debt time area

theorem portfolioAmounts105 (n : Nat) :
    (∃ values, answers rows ar req early ids cover positions extra face rs debt time area =
      some values ∧ n ∈ values) ↔
      ∃ ys, complete rows ar req early ys ∧ ∃ drafts : I → Draft ar rows,
        builtAll rows ar early ys drafts ∧ ∃ xs : List (Voucher P), xs.map Voucher.ref = rs ∧
        fits rows ar early ys drafts ids positions extra face xs policy ∧
        Vouchers.Distribution.amountAt debt time area xs = n := by
  have law (ys : I → Loaded P B) (drafts : I → Draft ar rows)
      (built : builtAll rows ar early ys drafts) :=
    possible105 drafts policy (fun i => fields (ys i).packet) ids (fun i => (ys i).packet.deal)
    (fun i => (positions i).review) (fun i => (positions i).out) (fun i => (ys i).path)
    (fun i => (positions i).portionId) (fun i => (positions i).start) extra face early
      (filed_all _ _ _ _ _ _ built) cover (fun i => (built i).facts.symm)
      (aligned_all _ _ _ _ _ _ built) rs debt time area n
  constructor
  · rintro ⟨values,read,m⟩
    unfold answers at read
    cases e : gather rows ar req early ids cover with
    | none => rw [e] at read; contradiction
    | some ys =>
      rw [e] at read
      cases read
      have ok := (gather_exact ..).mp e
      obtain ⟨drafts,built,_⟩ := together _ _ _ _ _ ok
      obtain ⟨xs,refs,pass,order,total⟩ := (law ys drafts built).mp m
      exact ⟨ys,ok,drafts,built,xs,refs,⟨pass,order⟩,total⟩
  rintro ⟨ys,ok,drafts,built,xs,refs,⟨pass,order⟩,total⟩
  rw [answers,(gather_exact ..).mpr ok]
  exact ⟨_,rfl,(law ys drafts built).mpr ⟨xs,refs,pass,order,total⟩⟩

end Common
end FromForm
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
