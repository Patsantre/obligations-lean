import Audit.BookFXRegisterFixed
namespace Obligations.Audit.BookFXRegister
open CurrencyClause CurrencyPayment CurrencyConsistency
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
open BookSite
open BookSiteRegister (Endpoint offices routed)
open BankPayment

structure Version where
  start : Endpoint
  moves : List (Move Endpoint)
  atDay : Nat
  sent : Endpoint
  transfer : Wire Nat Nat
  terms : Terms
  window : Days

def ordered (p : Endpoint) (t : Nat) : List (Move Endpoint) → Bool
  | [] => true
  | m::ms => decide (m.old = p ∧ t ≤ m.change.effectiveDay) &&
      ordered m.change.destination (m.change.effectiveDay+1) ms

theorem orderedExact (p : Endpoint) (t : Nat) (ms : List (Move Endpoint)) :
    ordered p t ms = true ↔ chain p t ms := by
  induction ms generalizing p t with
  | nil => simp [ordered,chain]
  | cons m ms ih => simp [ordered,chain,ih,and_assoc]

def view (v : Version) : BookSiteRegister.Version :=
  ⟨0,0,.wire v.start.office,fun _ => none,offices v.moves⟩

def fits (v : Version) (s : BookSiteRegister.Version) :=
  ordered v.start 0 v.moves && decide (BookSiteRegister.trace (view v) = BookSiteRegister.trace s)

def tied (v : Version) (r : BookSiteRegister.Record) :=
  chain v.start 0 v.moves ∧ BookSiteRegister.records (view v) r ∧
    ∀ d, (r.2 d).place = (location v.start d v.moves).office

theorem tiedExact (v : Version) (s : BookSiteRegister.Version) (ok : BookSiteRegister.fits s = true) :
    tied v (BookSiteRegister.record s) ↔ fits v s = true := by
  rw [tied, fits,Bool.and_eq_true,orderedExact,decide_eq_true_eq,BookSiteRegister.recordsExact]
  apply and_congr_right
  intro a
  obtain ⟨seq,loc⟩ := BookSiteRegister.project _ _ _ a
  have valid : BookSiteRegister.fits (view v) = true := by
    rw [BookSiteRegister.fits,Bool.and_eq_true,BookSiteRegister.orderedExact]
    exact ⟨rfl,seq⟩
  rw [BookSiteRegister.traceExact _ _ valid ok]
  constructor
  · exact fun h => h.1.2.symm
  intro e
  rw [← e]
  exact ⟨⟨valid,rfl⟩,loc⟩

def wireReading : Reading → WireConsistency.Reading
  | .sarbash => .sarbash
  | .plenum54 => .plenum54

def route (v : Version) (r : Reading) :=
  routed v.start v.moves v.atDay v.sent v.transfer (wireReading r)

inductive Report where
  | wrongDestination
  | notCredited
  | openDate (conditional : Curve)
  | dated (day : Nat) (price : Quote)
  deriving DecidableEq

def line (v : Version) (r : Reading) : Report :=
  match route v r with
  | none => .wrongDestination
  | some none => .openDate (curve r v.terms v.window)
  | some (some none) => .notCredited
  | some (some (some d)) => .dated d (quote r v.terms d)

def justifies (v : Version) (r : Reading) (y : Report) : Prop :=
  match route v r with
  | none => y = Report.wrongDestination
  | some none => ∃ c, y = Report.openDate c ∧ describes r v.terms v.window c
  | some (some none) => y = Report.notCredited
  | some (some (some d)) => ∃ q, y = Report.dated d q ∧ answer r v.terms d = claim q

theorem lineExact (v : Version) (r : Reading) (y : Report) :
    justifies v r y ↔ y = line v r := by
  unfold justifies line
  cases route v r with
  | none => rfl
  | some date =>
    cases date with
    | none => simp [describesExact]
    | some booked => cases booked <;> simp [quoteExact]

abbrev Entry := Report × Report
def result (v : Version) : Entry := (line v .sarbash,line v .plenum54)
def report (v : Version) (a : Entry) :=
  justifies v .sarbash a.1 ∧ justifies v .plenum54 a.2

theorem reportExact (v : Version) (a : Entry) : report v a ↔ a = result v := by
  cases a
  simp only [report,lineExact,Prod.mk.injEq,result]

end Obligations.Audit.BookFXRegister
