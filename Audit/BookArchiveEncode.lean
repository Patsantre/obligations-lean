import Audit.BookArchiveDiagnosis
import Audit.BookOrderFormCommonUnionSales
namespace Obligations.Audit.BookFill.ArchiveIntake
open Consistency Composition BookReadings BookChronology Identity Events Origin
open Sales.Timed.OrderAudit.FromForm
open Sales.Timed.OrderAudit.FromForm.Common
open Intake Intake.OriginTrace
variable {P B I : Type} [DecidableEq P] [DecidableEq B] {r : Profile}
set_option maxHeartbeats 320000
set_option maxRecDepth 8192
open Sales.Timed.OrderAudit
open Sales.Timed.OrderAudit.FromForm.Common.Union
variable (p : Packet P B) (v : Result String P)

def requestOf (i : Nat) : Request P B :=
  ⟨debtOf p.p,p.p.suretyPayment.day,courtId p.q,bankId (Events.raw p.bank),
    p.bank.candidate,p.bank.award,p.terms,p.other,p.contract,p.cut,p.day,p.wish,p.comparison,
    p.actor,p.facts,p.closed,p.hearing,p.cash,p.onDay,p.transfer,p.deal,p.difference,
    p.price,p.side,p.damage,p.path,p.attempt,p.second,p.group,p.job,p.exchange,
    (Desk.input (strip p) i).till,p.fin⟩

def ready (profile : Profile) := LocalChecks p ∧ p.q.reading = profile ∧ passes p = true

def recordedIn (a : Archive P) :=
  payment a.journal (debtOf p.p) p.p.suretyPayment.day = some p.p ∧
  courtAt a (courtId p.q) = some p.q ∧
  Events.bankAt a (bankId (Events.raw p.bank)) = some (Events.raw p.bank) ∧ evidence a p v

theorem encode (a : Archive P) (h : ready p r) (m : processing p = some v)
    (e : recordedIn p v a) (i : Nat) (k : p.till.file.wires.rows.get? i = some p.till.transfer) :
    ArchiveIntake.load a (requestOf p i) r = some p := by
  obtain ⟨pay,ct,b,ev⟩ := e
  have found : Common.lookup a (requestOf p i) (Desk.input (strip p) i) :=
    ⟨_,_,_,pay,ct,b,rfl⟩
  have form : Desk.describes (Desk.input (strip p) i) (strip p) := ⟨rfl,k,h.1.till⟩
  obtain ⟨w,s,g⟩ := (admission p h.1 h.2.1).mp h.2.2
  have eq : v = w := Option.some.inj (m.symm.trans ((Intake.compute_exact ..).mpr g.input.1))
  subst w
  exact (ArchiveIntake.load_exact ..).mpr ⟨_,found,form,v,ev,s,g,origin _ _ _ _ _ found form ev g⟩

theorem archive_exact (a : Archive P) (profile : Profile) :
    (∃ req, ArchiveIntake.load a req profile = some p) ↔
      ready p profile ∧ ∃ w, processing p = some w ∧ recordedIn p w a := by
  constructor
  · rintro ⟨req,m⟩
    obtain ⟨form,h,g,w,ev,s,k,_⟩ := (ArchiveIntake.load_exact ..).mp m
    obtain ⟨x,y,z⟩ := keys _ _ _ _ h g
    have read : p.q.reading = profile := by rw [← k.court]; exact s.reading
    have localOK : LocalChecks p := ⟨g.2.2⟩
    exact ⟨⟨localOK,read,(admission p localOK read).mpr ⟨_,_,k⟩⟩,w,
      (Intake.compute_exact ..).mpr k.input.1,x,y,z,ev⟩
  rintro ⟨h,w,m,e⟩
  obtain ⟨i,k⟩ := Desk.member.mp h.1.till.checked.first
  exact ⟨_,encode p w a h m e i k⟩

end Obligations.Audit.BookFill.ArchiveIntake
