import Audit.BookOrderFormRun
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I K : Type} [DecidableEq P]
namespace FromForm
variable {B : Type} [DecidableEq B] (z : Intake.Packet P B)
  (rows : List (Notice String)) (o : Order) (s : Summary String P)
open BookSuretyPayment
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
open Timeline Timeline.Slices Timeline.Slices.Vouchers
variable (form : Intake.Desk.Form P B) (early : Early) (x : Loaded P B)
variable (c : Claims P) (docs : List (Voucher P))

open Distribution
variable (rs : List (Vouchers.Record P)) (debt : DebtId) (time : Moment) (area : Subsidiary.Portion)

def answers :=
  (load rows form early).map fun y =>
    amounts (solutions c.face rs (evaluate rows early y c)) debt time area

theorem answers105 (f : Policy P) (n : Nat) :
    (∃ values, answers rows form early c rs debt time area = some values ∧ n ∈ values) ↔
      ∃ y, ∃ xs : List (Voucher P), inputs rows form early y ∧ xs.map Voucher.ref = rs ∧
        realized rows early y c xs f ∧ Distribution.amountAt debt time area xs = n := by
  constructor
  · rintro ⟨values,read,m⟩
    unfold answers at read
    cases e : load rows form early with
    | none => rw [e] at read; contradiction
    | some y =>
      rw [e] at read
      cases read
      have ok := (load_exact ..).mp e
      obtain ⟨d,h⟩ := admitted rows form early y ok
      obtain ⟨xs,refs,pass,order,total⟩ := (possible105 (fun _ => d) f
        _ [()] (fun _ => y.packet.deal) (fun _ => c.review) (fun _ => c.out) (fun _ => y.path) (fun _ => c.portionId)
        (fun _ => c.start) c.extra c.face early (h.filedAt f) (by intro i; cases i; simp)
        (fun _ => h.facts.symm) (h.risk f) rs debt time area n).mp m
      exact ⟨y,xs,ok,refs,⟨d,h,pass,order⟩,total⟩
  rintro ⟨y,xs,ok,refs,⟨d,h,pass,order⟩,total⟩
  rw [answers,(load_exact ..).mpr ok]
  exact ⟨_,rfl,(possible105 (fun _ => d) f
    _ [()] (fun _ => y.packet.deal) (fun _ => c.review) (fun _ => c.out) (fun _ => y.path) (fun _ => c.portionId)
    (fun _ => c.start) c.extra c.face early (h.filedAt f) (by intro i; cases i; simp)
    (fun _ => h.facts.symm) (h.risk f) rs debt time area n).mpr ⟨xs,refs,pass,order,total⟩⟩

end FromForm
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
