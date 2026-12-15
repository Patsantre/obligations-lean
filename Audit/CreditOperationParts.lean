import Audit.CreditOperations

namespace Obligations.Audit.CreditOperationParts
open Discharge CreditOperations PaymentCreditParts
open Surety (Moment)
open Subsidiary (Portion)
open CoverageMultiplicity
variable {P : Type} [DecidableEq P]
variable (b : Book String P) (k : Target String P) (t : Moment)
  (d : Duty String P) (c : Delay.Case String P)

def spans (r : Row P) : Portion :=
  match r.extent with
  | .whole => d.case.whole
  | .part p => p

def operations := distinct (directRows b k t)
def parts := (operations b k t).map (spans d)

theorem confirmed (found : b.findDuty k = .ok d) (read : b.history k t t = .ok c)
    (x : Row P) (m : x ∈ operations b k t) :
    (spans d x).hi ≤ c.schedule.units ∧ spans d x ∈ paid c t t := by
  have consistentRows := consistent b k t d c found read
  obtain ⟨mem,target,time,perf,yes⟩ :=
    (CreditOperations.member ..).mp ((retains _ consistentRows x).mp m)
  have date : t.before x.when = false := by simp [time,Moment.before]
  obtain ⟨p,range,conclusion⟩ := b.history_records_confirmed k d t t c found read x mem target date
  have shape : spans d x = p ∧ p.hi ≤ d.case.schedule.units := by
    cases he : x.extent <;> rw [he] at range <;> simp only [spans,he,Duty.range] at range ⊢
    all_goals
      split at range
      · contradiction
      rename_i ok
      cases range
      refine ⟨rfl,?_⟩
      simp [Delay.Case.whole] at ok ⊢ <;> omega
  have frame := (b.history_preserves_facts k d t t c found read).2
  have size : c.schedule.units = d.case.schedule.units := by rw [frame]
  have link : c.schedule.ref = d.case.schedule.ref := by rw [frame]
  obtain ⟨e,inside,ref,_,when,part,reason,known⟩ := conclusion yes
  have actual : e.reason = .performance := by
    unfold LedgerRow.perf at perf
    cases hg : x.ground <;> rw [hg] at perf reason <;> first | contradiction | exact reason
  rw [shape.1,size]
  exact ⟨shape.2,(memPaid ..).mpr ⟨e,inside,when.trans time,actual,
    ⟨ref.trans link.symm,by simp [Delay.Side.reached,when,time,Moment.before],known⟩,part⟩⟩

theorem included (found : b.findDuty k = .ok d) (read : b.history k t t = .ok c) :
    ∀ p ∈ parts b k t d, p ∈ paid c t t := by
  intro p m
  obtain ⟨x,mem,rfl⟩ := List.mem_map.mp m
  exact (confirmed b k t d c found read x mem).2

def sum : List Portion → Nat
  | [] => 0
  | p :: ps => (p.hi - p.lo) + sum ps

theorem money (found : b.findDuty k = .ok d) (read : b.history k t t = .ok c) :
    sum (parts b k t d) = gross c.schedule.units (parts b k t d) := by
  have cap : ∀ p ∈ parts b k t d, p.hi ≤ c.schedule.units := by
    intro p m
    obtain ⟨x,mem,rfl⟩ := List.mem_map.mp m
    exact (confirmed b k t d c found read x mem).1
  generalize parts b k t d = ps at cap ⊢
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [sum,gross,Nat.min_eq_right (cap p (.head _)),ih (fun q m => cap q (.tail _ m))]

theorem difference (found : b.findDuty k = .ok d) (read : b.history k t t = .ok c) :
    let n := c.schedule.units
    let ps := parts b k t d
    let full := paid c t t
    sum ps + BookGrowth.added n ps full = net n full + excess n ps := by
  dsimp only
  rw [money b k t d c found read,gross_eq,BookGrowth.count _ _ _ (included b k t d c found read)]
  omega

end Obligations.Audit.CreditOperationParts
