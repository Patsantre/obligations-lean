import Audit.BookOrderFormBuild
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
variable (form : Intake.Desk.Form P B) (early : Early)

def timing (p : Intake.Packet P B) (e : Early) : Order :=
  fun lot => e (debtOf p.p) lot.id

structure Loaded (P B : Type) [DecidableEq P] [DecidableEq B] where
  packet : Intake.Packet P B
  summary : Summary String P
  path : DebtPath P

def load :=
  (Intake.Desk.readForm form).bind fun doc =>
  (Intake.decode doc).bind fun p =>
  (read p rows (timing p early)).bind fun data =>
  (Intake.route p.path).bind fun path => some (Loaded.mk p data path)

variable (x : Loaded P B)
def inputs :=
  Intake.Desk.describes form (Intake.strip x.packet) ∧
  read x.packet rows (timing x.packet early) = some x.summary ∧
  Intake.raw x.path = x.packet.path ∧ PathOK x.path

theorem load_exact : load rows form early = some x ↔ inputs rows form early x := by
  simp only [load,Option.bind_eq_some,Intake.Desk.read_exact,Intake.decode_exact,Intake.route_exact]
  constructor
  · rintro ⟨_,desc,p,rfl,summary,run,path,good,e⟩
    cases e
    exact ⟨desc,run,good⟩
  rintro ⟨desc,run,good⟩
  exact ⟨_,desc,x.packet,rfl,x.summary,run,x.path,good,rfl⟩

def journalOf := archive x.packet (timing x.packet early) x.summary

theorem admitted (h : inputs rows form early x) :
    ∃ d : Draft (journalOf early x) rows, Built x.packet rows (timing x.packet early) x.summary d :=
  build _ _ _ _ h.1.2.2 h.2.1

end FromForm
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
