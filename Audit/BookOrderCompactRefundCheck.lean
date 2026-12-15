import Audit.BookOrderCompactRefundEvents
namespace Obligations.Audit.FiniteConsistency
open BookFill BookFill.Sales BookFill.Sales.Timed BookFill.Sales.Timed.OrderAudit
open Timeline Timeline.Slices Timeline.Slices.Vouchers
open FromForm FromForm.Common FromForm.Common.Union.Calendar
open FromForm.Common.Union.Calendar.Court FromForm.Common.Union.Calendar.Court.Recovered

variable {P B J Q : Type} [DecidableEq P] [DecidableEq B]
open Surety (Moment)
open Subsidiary (Portion)
open PortionPartitionConsistency
namespace History
namespace Refunds
variable (rs : List Refund) (watch : Q → Entry J) (f : J → Amounts)

def inspectReturns := rs.all fun x =>
  decide (x.part.lo < x.part.hi ∧ x.start.before x.stop = true) &&
  rs.all fun y => @decide (validPair x y) (by unfold validPair; infer_instance)

theorem inspectReturns_exact : inspectReturns rs = true ↔ sound rs := by
  simp only [inspectReturns,sound,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq]

def uninterrupted (d : DebtId) (i : Nat) (s t : Moment) :=
  decide (t.before s = false) && rs.all fun x =>
    @decide (hits x d i → s.before x.stop = true → t.before x.stop = true)
      (by unfold hits; infer_instance)

theorem uninterrupted_exact (d : DebtId) (i : Nat) (s t : Moment) :
    uninterrupted rs d i s t = true ↔ carries rs d i s t := by
  simp only [uninterrupted,carries,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq]

def compareRows (q r : Q) :=
  if (watch q).debt = (watch r).debt then
    (overlap watch q r).all fun i =>
      decide (uninterrupted rs (watch q).debt i (watch q).time (watch r).time = true →
        f (watch q).file (watch q).debt (watch q).time ⟨i,i+1⟩ = 1 →
        f (watch r).file (watch r).debt (watch r).time ⟨i,i+1⟩ = 1)
  else true

theorem compare_exact (q r : Q) :
    compareRows rs watch f q r = true ↔ agreesAt rs watch f q r := by
  simp only [compareRows,agreesAt,paid]
  split
  · rename_i h
    simp only [List.all_eq_true,overlap_exact,decide_eq_true_eq,uninterrupted_exact]
    exact ⟨fun k _ i m n => k i ⟨m,n⟩,fun k i m => k h i m.1 m.2⟩
  rename_i h
  exact iff_of_true rfl (fun e => False.elim (h e))

variable {R : Type} (eqs : R → Equation J)
abbrev Request (rs : List Refund) (Q R : Type) := Task (Tags rs Q) R

def filesFor : Tags rs Q → List J
  | .inl q => [(watch q).file]
  | .inr _ => []

def required : Request rs Q R → List J
  | .inl p => filesFor rs watch p.1 ++ filesFor rs watch p.2
  | .inr r => depends (eqs r)

def testOne : Request rs Q R → (J → Amounts) → Bool
  | .inl p => fun g => compareRows rs (entryFor rs watch) (reports g) p.1 p.2
  | .inr r => check (eqs r)

theorem report_eq (q : Tags rs Q) (g : J → Amounts)
    (e : agreesOn (filesFor rs watch q) f g) :
    reports f (entryFor rs watch q).file = reports g (entryFor rs watch q).file := by
  cases q with
  | inl v => exact e _ (.head _)
  | inr v => rfl

theorem localTest : supported (fun q g => testOne rs watch eqs q g = true) (required rs watch eqs) := by
  intro p
  cases p with
  | inl p =>
    intro x y h
    have l := report_eq rs watch x p.1 y (fun _ m => h _ (List.mem_append_of_mem_left _ m))
    have r := report_eq rs watch x p.2 y (fun _ m => h _ (List.mem_append_of_mem_right _ m))
    simp only [testOne,compare_exact,agreesAt,paid,l,r]
    exact id
  | inr q => exact check_local (eqs q)

end Refunds
end History
end Obligations.Audit.FiniteConsistency
