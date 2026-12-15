import Audit.BookArchiveRestore
import Audit.BookOrderFormCommonUnionCalendarCourtRecord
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
namespace Family
variable (ps : I → Packet P B) (vs : I → Result String P)

open Common.Union.Calendar Common.Union.Calendar.Court
structure CalendarFor (p : Packet P B) where
  active : Cycle p.p.opening.terms.activeOn
  rates : Cycle p.bank.rates.calendar
  liability : Cycle p.bank.rates.responsibility
  interest : AccountData p.q.interest.history.account

variable (cal : ∀ i, CalendarFor (ps i))
def paymentAt (i : I) : Payment P := ⟨(ps i).p,(cal i).active⟩
def lenderAt (i : I) : Bank P := ⟨bank ps i,(cal i).rates,(cal i).liability⟩
def court (i : I) : Certified P := ⟨(ps i).q,(cal i).interest⟩

def sameAmount (x y : Option Int) := match x,y with
  | some n,some m => decide (m = n)
  | _,_ => true

theorem sameAmount_exact (x y : Option Int) :
    sameAmount x y = true ↔ ∀ n m, x = some n → y = some m → m = n := by
  cases x <;> cases y <;> simp [sameAmount]

def compare (i j : I) :=
  (if payKey (ps j).p = payKey (ps i).p then matchesPayment (paymentAt ps cal j) (paymentAt ps cal i) else true) &&
  (if courtId (ps j).q = courtId (ps i).q then matchesCourt (court ps cal j) (court ps cal i) else true) &&
  (if keyOf (bank ps j) = keyOf (bank ps i) then
    matchesEntry (lenderAt ps cal j) (lenderAt ps cal i) && sameAmount (ps i).difference (ps j).difference
  else true)

def checkKeys (ids : List I) := ids.all fun i => ids.all (compare ps cal i)

theorem checkKeys_exact (ids : List I) (cover : ∀ i, i ∈ ids) :
    checkKeys ps cal ids = true ↔ compatibleKeys ps := by
  have aux (t : Prop) [Decidable t] (x : Bool) :
      (if t then x else true) = true ↔ (t → x = true) := by by_cases h : t <;> simp [h]
  simp only [checkKeys,List.all_eq_true,compare,Bool.and_eq_true,aux,exact_payment,
    exact_court,exact_entry,sameAmount_exact,paymentAt,lenderAt,court,keyOf]
  constructor
  · intro test i j
    obtain ⟨⟨p,q⟩,b⟩ := test i (cover i) j (cover j)
    exact ⟨p,q,fun h => (b h).1,fun h => (b h).2⟩
  intro ok i _ j _
  obtain ⟨p,q,b,e⟩ := ok i j
  exact ⟨⟨p,q⟩,fun h => ⟨b h,e h⟩⟩
end Family
end Obligations.Audit.BookFill.ArchiveIntake
