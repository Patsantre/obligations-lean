import Audit.BookOrderFormLoad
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
structure Claims (P : Type) where
  review : BookFill.Review P
  out : Rival.Report P
  portionId : String
  start : Nat
  extra : List (Offer P)
  face : DebtId → Nat

variable (c : Claims P) (docs : List (Voucher P))

def evaluate := Vouchers.verify (journalOf early x).journal rows
    (fun _ : Unit => fields x.packet) [()] (fun _ => x.packet.deal)
    (fun _ => c.review) (fun _ => c.out) (fun _ => x.path) (fun _ => c.portionId)
    (fun _ => c.start) c.extra c.face early docs

def run := (load rows form early).bind fun data => evaluate rows early data c docs

def realized (f : Policy P) :=
  ∃ d : Draft (journalOf early x) rows,
    Built x.packet rows (timing x.packet early) x.summary d ∧
    documented (fun _ => d) f (fun _ : Unit => fields x.packet) [()] (fun _ => x.packet.deal)
    (fun _ => c.review) (fun _ => c.out) (fun _ => x.path) (fun _ => c.portionId)
    (fun _ => c.start) c.extra c.face early docs ∧
    scheduled (fun _ => d) f (fun _ => fields x.packet) [()] early

theorem form105 (f : Policy P) :
    run rows form early c docs = some true ↔
      ∃ y, inputs rows form early y ∧ realized rows early y c docs f := by
  rw [run,Option.bind_eq_some]
  constructor
  · rintro ⟨y,read,pass⟩
    have ok := (load_exact ..).mp read
    obtain ⟨d,h⟩ := admitted rows form early y ok
    exact ⟨y,ok,d,h,(verify105 (fun _ => d) f _ _ _ _ _ _ _ _ _ _ _ _
      (h.filedAt f) (by intro i; cases i; simp) (fun _ => h.facts.symm) (h.risk f)).mp pass⟩
  rintro ⟨y,ok,d,h,a,b⟩
  exact ⟨y,(load_exact ..).mpr ok,(verify105 (fun _ => d) f _ _ _ _ _ _ _ _ _ _ _ _
    (h.filedAt f) (by intro i; cases i; simp) (fun _ => h.facts.symm) (h.risk f)).mpr ⟨a,b⟩⟩

end FromForm
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
