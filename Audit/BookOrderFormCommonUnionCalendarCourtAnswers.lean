import Audit.BookOrderFormCommonUnionCalendarCourtRun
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
variable (courts : I → List (Certified P)) (parts : I → File P)
  (req : I → Request P B) (early : Early) (xs : I → Loaded P B)
  (ids : List I) (cover : ∀ i, i ∈ ids)
local notation "sources" => fun i => readFile (courts i) (parts i)
variable (positions : I → Position P) (extra : List (Offer P)) (face : DebtId → Nat)
  (docs : List (Voucher P))

open Vouchers.Distribution
variable (rs : List (Vouchers.Record P)) (debt : DebtId) (time : Moment) (area : Subsidiary.Portion)

def answers :=
  (resolve rows courts parts req early ids cover).map fun ys =>
    amounts (solutions face rs
      (Common.evaluate rows (consolidate courts parts ids) early ys ids positions extra face))
      debt time area

theorem answers105 (n : Nat) :
    (∃ values, answers rows courts parts req early ids cover positions extra face rs debt time area =
      some values ∧ n ∈ values) ↔
      ∃ ys, original rows sources req early ys ∧ ∃ a, (∀ i, Includes (readFile (courts i) (parts i)) a) ∧
        ∃ vs : List (Voucher P), vs.map Voucher.ref = rs ∧
          validIn rows req early ys ids positions extra face vs a ∧
          Vouchers.Distribution.amountAt debt time area vs = n := by
  let db := consolidate courts parts ids
  have law (ys : I → Loaded P B) (ok : complete rows db req early ys) :
      n ∈ amounts (solutions face rs (Common.evaluate rows db early ys ids positions extra face))
        debt time area ↔
      ∃ vs : List (Voucher P), vs.map Voucher.ref = rs ∧
        validIn rows req early ys ids positions extra face vs db ∧
        Vouchers.Distribution.amountAt debt time area vs = n := by
    obtain ⟨ds,built,_⟩ := together _ _ _ _ _ ok
    let f : Policy P := fun _ => none
    have result := possible105 ds f (fun i => fields (ys i).packet) ids (fun i => (ys i).packet.deal)
      (fun i => (positions i).review) (fun i => (positions i).out) (fun i => (ys i).path)
      (fun i => (positions i).portionId) (fun i => (positions i).start) extra face early
      (filed_all _ _ _ _ _ _ built) cover (fun i => (built i).facts.symm)
      (aligned_all _ _ _ _ _ _ built) rs debt time area n
    constructor
    · intro m
      obtain ⟨vs,e,doc,order,v⟩ := result.mp m
      have pass := (evaluate_exact _ _ _ _ _ _ _ _ _ vs f cover built).mpr ⟨doc,order⟩
      exact ⟨vs,e,(valid_exact _ _ _ _ _ _ _ _ _ _ cover).mpr ⟨ok,pass⟩,v⟩
    rintro ⟨vs,e,h,v⟩
    have pass := ((valid_exact _ _ _ _ _ _ _ _ _ _ cover).mp h).2
    have fits := (evaluate_exact _ _ _ _ _ _ _ _ _ vs f cover built).mp pass
    exact result.mpr ⟨vs,e,fits.1,fits.2,v⟩
  constructor
  · rintro ⟨values,read,m⟩
    unfold answers at read
    cases e : resolve rows courts parts req early ids cover with
    | none => rw [e] at read; contradiction
    | some ys =>
      rw [e] at read
      cases read
      obtain ⟨own,h⟩ := (resolve_exact ..).mp e
      exact ⟨ys,own,db,keep courts parts ids cover,
        (law ys ((assemble_exact _ _ _ _ _ _ _ cover own).mpr h)).mp m⟩
  rintro ⟨ys,own,a,inc,vs,refs,h,total⟩
  obtain ⟨good,pass⟩ := (valid_exact _ _ _ _ _ _ _ _ _ _ cover).mp h
  have existsDB : possible rows sources req early ys := ⟨a,inc,good⟩
  have ok := (assemble_exact _ _ _ _ _ _ _ cover own).mpr existsDB
  rw [answers,(resolve_exact ..).mpr ⟨own,existsDB⟩]
  refine ⟨_,rfl,(law ys ok).mpr ⟨vs,refs,?_,total⟩⟩
  exact (valid_exact _ _ _ _ _ _ _ _ _ _ cover).mpr
    ⟨ok,(stable _ _ _ _ _ _ _ _ _ _ _ ok good).trans pass⟩


end Court
end Calendar
end Union
end Common
end FromForm
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
