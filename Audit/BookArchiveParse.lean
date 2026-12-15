import Audit.BookArchiveCalendars
namespace Obligations.Audit.BookFill.ArchiveIntake
open Consistency Composition BookReadings BookChronology Identity Events Origin
open Sales.Timed.OrderAudit.FromForm
open Sales.Timed.OrderAudit.FromForm.Common
open Intake Intake.OriginTrace
variable {P B I : Type} [DecidableEq P] [DecidableEq B] {r : Profile}
set_option maxHeartbeats 320000
set_option maxRecDepth 8192
namespace Family
open Common.Union.Calendar Common.Union.Calendar.Court
variable (form : Desk.Form P B)

structure Tables where
  active : Cycle form.p.opening.terms.activeOn
  rates : Cycle form.bank.rates.calendar
  liability : Cycle form.bank.rates.responsibility
  interest : AccountData form.q.interest.history.account

def tablesOf (p : Packet P B) (t : Tables form) (h : Desk.describes form (strip p)) :
    CalendarFor p := by
  obtain ⟨eq,_,_⟩ := h
  generalize form.till.index = n at eq
  subst form
  exact ⟨t.active,t.rates,t.liability,t.interest⟩

def parse : Option (Packet P B) :=
  (Desk.readForm form).bind fun doc =>
  (Intake.decode doc).bind fun p =>
    if p.q.reading = sarbash ∧ passes p = true then some p else none

theorem parse_exact (p : Packet P B) :
    parse form = some p ↔ Desk.describes form (strip p) ∧ ready p sarbash := by
  simp only [parse,Option.bind_eq_some,Desk.read_exact,Intake.decode_exact]
  constructor
  · rintro ⟨_,h,x,rfl,e⟩
    split at e
    · rename_i ok
      cases e
      exact ⟨h,⟨h.2.2⟩,ok⟩
    contradiction
  exact fun h => ⟨_,h.1,p,rfl,if_pos h.2.2⟩

variable (forms : I → Desk.Form P B) (ids : List I) (cover : ∀ i, i ∈ ids)
def allParsed := ids.all fun i => (parse (forms i)).isSome
variable (h : allParsed forms ids = true)
def readPacket (i : I) := (parse (forms i)).get (List.all_eq_true.mp h i (cover i))
theorem read_ok (i : I) : parse (forms i) = some (readPacket forms ids cover h i) := by
  unfold readPacket
  exact (Option.some_get _).symm

local notation "ps" => readPacket forms ids cover h
theorem data_ok (i : I) : Desk.describes (forms i) (strip (ps i)) ∧ ready (ps i) sarbash :=
  (parse_exact ..).mp (read_ok forms ids cover h i)

def recompute (i : I) :=
  (processing (ps i)).get ((Bool.and_eq_true ..).mp ((Bool.and_eq_true ..).mp
    (data_ok forms ids cover h i).2.2.2).1).1

theorem recompute_ok : calculated ps (recompute forms ids cover h) := by
  intro i
  exact (Option.some_get _).symm

def replayRequest (i : I) := requestOf (ps i) (forms i).till.index
def calendars (tabs : ∀ i, Tables (forms i)) (i : I) :=
  tablesOf _ _ (tabs i) (data_ok forms ids cover h i).1
end Family
end Obligations.Audit.BookFill.ArchiveIntake
