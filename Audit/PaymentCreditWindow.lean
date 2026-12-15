import Audit.ConfirmedCoverage
import Audit.LedgerPacts

namespace Obligations.Audit.PaymentCreditWindow
open Delay Discharge
open Surety (Moment)
open Subsidiary (Portion)
variable {P : Type} [DecidableEq P]
variable (h : Case String P) (p : Portion) (cut seen : Moment)

def relevant := h.ends.filter (·.ref == h.schedule.ref)
def times := (h.schedule.paid.map (·.when) ++
  ((relevant h).filter (·.reason == EndReason.performance)).map (·.when)).eraseDups
def tied (t : Moment) := (relevant h).any (fun e => e.when == t && e.reason != EndReason.performance)
def others (t : Moment) := {h with ends := h.ends.filter (fun e =>
    e.when != t || e.reason != EndReason.performance)}

def balance (pieces : List Portion) := p.hi - p.lo - p.covered pieces
def prior (t : Moment) :=
  if t == h.schedule.opens then p.hi - p.lo
  else balance p (SideCoverage.closed .beforeEvent h t seen)
def basis (t : Moment) :=
  if tied h t then balance p (ConfirmedCoverage.closed (others h t) t seen)
  else prior h p seen t
def credit (t : Moment) := basis h p seen t - balance p (ConfirmedCoverage.closed h t seen)

def post (rows : List Entry) (t : Moment) :=
  if cut.before t then rows else
  let amount := credit h p seen t
  if amount > 0 then ⟨t,amount⟩ :: rows else rows

def valid := h.interruptions = [] ∧ h.barriers = [] ∧ h.schedule.paid = [] ∧
  h.schedule.completeThrough = cut ∧ seen.before cut = false ∧ p.lo ≤ p.hi ∧ p.hi ≤ h.schedule.units

theorem clock (t : Moment) (le : cut.before t = false) (known : seen.before cut = false) :
    seen.before t = false := by
  simp [Moment.before] at *
  omega

theorem before (t : Moment) (ok : valid h p cut seen)
    (le : cut.before t = false) (start : t.before h.schedule.opens = false)
    (n : Nat) (read : (if t == h.schedule.opens then pure (p.hi-p.lo) else
      (h.position p t seen .beforeEvent).map (·.outstanding)) = .ok n) :
    n = prior h p seen t := by
  unfold prior
  split at read
  · rename_i eq
    rw [if_pos eq]
    cases read
    rfl
  rename_i ne
  rw [if_neg ne]
  obtain ⟨v,hv,rfl⟩ := LedgerPacts.unmap _ _ _ read
  obtain ⟨w,b,a,time,known,lo,hi⟩ := ok
  have reached : Side.beforeEvent.reached t h.schedule.opens = true := by
    cases t
    cases eq : h.schedule.opens
    rw [eq] at start ne
    simp [Side.reached,Moment.before] at *
    omega
  exact SideCoverage.amount .beforeEvent h t seen ⟨w,b,a,reached⟩ p v
    (clock cut seen t le known) (by rw [time]; exact le) lo hi hv

theorem after (t : Moment) (ok : valid h p cut seen) (le : cut.before t = false)
    (start : t.before h.schedule.opens = false)
    (v : Position) (read : h.position p t seen = .ok v) :
    v.outstanding = balance p (ConfirmedCoverage.closed h t seen) := by
  obtain ⟨w,b,a,time,known,lo,hi⟩ := ok
  exact ConfirmedCoverage.amount h t seen ⟨w,b,a,by simp [Side.reached,start]⟩ p v
    (clock cut seen t le known) (by rw [time]; exact le) lo hi read

end Obligations.Audit.PaymentCreditWindow
