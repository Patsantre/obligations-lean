import Audit.BookArchiveEncode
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

def event (slot report : Nat) : Events.Sale String :=
  ⟨debtOf p.p,p.p.suretyPayment.day,⟨p.onDay,slot⟩,report,v.split⟩

def adjustment := match p.difference with
  | none => []
  | some n => [(bankId (Events.raw p.bank),n)]

def single : Archive P :=
  ⟨⟨[p.p],[event p v 0 p.day]⟩,[Events.raw p.bank],[p.q],adjustment p⟩

theorem admissibleDate (h : verified p v) :
    Events.available (debtOf p.p) p.cut p.day (event p v 0 p.day) = true := by
  obtain ⟨_,_,_,_,_,link,_,_,sold,_⟩ := h.1
  have a := link.2.2.2.1
  have b := sold.afterInterest
  have c := sold.booked
  have d := sold.ended
  simp [Events.available,event,Surety.Moment.before]
  omega

theorem singleRecorded (h : verified p v) : recordedIn p v (single p v) := by
  have ok := admissibleDate p v h
  refine ⟨?_,?_,?_,⟨event p v 0 p.day,?_,rfl,rfl,rfl⟩,?_⟩
  · simp [payment,single,Events.unique]
  · simp [courtAt,single,Events.unique]
  · simp [Events.bankAt,single,Events.unique]
  · simp [Events.saleAt,single,ok,Events.unique]
  intro n e
  simp [single,adjustment,e,amountAt,List.filterMap,Events.unique]

theorem representable (profile : Profile) :
    (∃ a req, ArchiveIntake.load a req profile = some p) ↔ ready p profile := by
  constructor
  · exact fun ⟨a,m⟩ => ((archive_exact p a profile).mp m).1
  intro h
  obtain ⟨w,g,_⟩ := (passes_exact p).mp h.2.2
  exact ⟨single p w,(archive_exact ..).mpr ⟨h,w,(Intake.compute_exact ..).mpr g.1,
    singleRecorded p w g⟩⟩

variable {form : Desk.Form P B} (d : OriginTrace.File form r)
def rebuild := single d.packet d.data.result
def reissue := requestOf d.packet form.till.index

theorem roundTrip : ArchiveIntake.load (rebuild d) (reissue d) r = some d.packet :=
  encode _ _ _ ⟨d.data.checks,d.reading,(data_exact _ |>.mp ⟨d.data⟩).2⟩
    ((Intake.compute_exact ..).mpr d.data.input.1) (singleRecorded _ _ d.data.input) _
    d.original.2.1

theorem sourceFixed (a : Archive P) (req : Request P B) (e : Input a req r)
    (same : e.file.packet = d.packet) : e.file.start = d.start := by
  obtain ⟨_,_,⟨p₁,o₁,h₁,v₁⟩,_⟩ := e
  obtain ⟨p₂,o₂,h₂,v₂⟩ := d
  change p₁ = p₂ at same
  subst p₂
  have eq := OriginTrace.deterministic p₁ v₁ v₂
  subst v₂
  rfl

end Obligations.Audit.BookFill.ArchiveIntake
