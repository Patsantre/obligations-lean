import Audit.PaymentCreditTotal
import Audit.BatchCounterAsOf

namespace Obligations.Audit.BatchCounterCredit
open JournalDelta PaymentCreditParts PaymentCreditRead
open BatchCounterSeries BatchCounterArchive BatchCounterClosed BatchCounterBands BatchCounterTotals
open BatchSetoffSeries (File Case)
open Discharge
open Surety (Moment)
open Subsidiary (Portion)
variable {P Q R : Type} [DecidableEq P]

def elsewhere (face : Nat) (prior slices payments : List Portion) :=
  tally face (fun u => hit payments u && hit prior u && !hit slices u)

theorem split (face : Nat) (prior slices payments : List Portion)
    (all : ∀ p ∈ slices, p ∈ prior) :
    priorOverlap face prior payments =
      priorOverlap face slices payments + elsewhere face prior slices payments := by
  simp only [priorOverlap,elsewhere,tally]
  induction face with
  | zero => rfl
  | succ n ih =>
    simp only [PortionPartitionConsistency.unitSum,Nat.zero_add,ih]
    cases m : hit slices n with
    | false =>
      cases hit payments n <;> cases hit prior n <;> simp only [Bool.and_false,Bool.and_true,
        Bool.not_false,if_true,Bool.false_eq_true,if_false] <;> omega
    | true =>
      obtain ⟨p,h,yes⟩ := List.any_eq_true.mp m
      have inside : hit prior n = true := List.any_eq_true.mpr ⟨p,all p h,yes⟩
      simp only [inside,Bool.not_true,Bool.and_false,Bool.and_true,Bool.false_eq_true,if_false]
      omega

variable (b : Book String P) (k : Target String P) (d : Duty String P) (t : Moment)
  (c : Delay.Case String P)

theorem otherEnd (found : b.findDuty k = .ok d) (hist : b.history k t t = .ok c)
    (x : Discharge.Record String P) (m : x ∈ b.records) (p : Portion) (id : String)
    (yes : JournalRecords.posted k t t id p x = true) :
    p ∈ rest c t t := by
  simp [JournalRecords.posted] at yes
  obtain ⟨⟨⟨⟨target,ground⟩,extent⟩,date⟩,proof⟩ := yes
  obtain ⟨q,range,add⟩ := b.history_records_confirmed k d t t c found hist x m target date
  rw [extent] at range
  have same : p = q := by
    simp only [Duty.range] at range
    split at range
    · contradiction
    exact Except.ok.inj range
  subst q
  obtain ⟨e,mem,ref,_,time,part,reason,known⟩ :=
    add (by simp [ground,Ground.applies,proof,Delay.together])
  have frame := (b.history_preserves_facts k d t t c found hist).2
  have link : c.schedule.ref = d.case.schedule.ref := by rw [frame]
  exact (memRest ..).mpr ⟨e,mem,.inr (by simp [reason,ground]),
    ⟨ref.trans link.symm,by simp [Delay.Side.reached,time,date],known⟩,part⟩

def supports (vs : List (Posting P)) :=
  ∀ k d c, b.findDuty k = .ok d → b.history k t t = .ok c →
    ∀ p ∈ slices k vs, p ∈ rest c t t

theorem support (vs : List (Posting P)) (day : Nat) (rs : Records P)
    (incl : ∀ x ∈ rs, x ∈ b.records) (dates : dated day rs)
    (partsEq : ∀ j, parts j rs = ((slices j vs).map Extent.part).reverse) :
    supports b ⟨day,0⟩ vs := by
  intro j duty h found hist p mem
  obtain ⟨x,m,target,ext⟩ := (membership j rs vs p (partsEq j)).mp mem
  obtain ⟨id,q,yes⟩ := dates x m
  rw [target] at yes
  have same := yes
  simp [JournalRecords.posted,ext] at same
  have eq : p = q := same.1.1.2
  subst q
  exact otherEnd b j duty _ h found hist x (incl x m) p id yes

def law (vs : List (Posting P)) :=
  ∀ k d c rows, b.findDuty k = .ok d → b.history k t t = .ok c →
    ConfirmedCoverage.Plain d.case t → d.case.schedule.opens ≠ t →
    b.performanceCredits k .whole t t = .ok rows →
    let face := c.schedule.units
    let payments := paid c t t
    let matched := slices k vs
    (∀ moment, PaymentCreditTotal.count moment rows ≤ 1) ∧
    PaymentCreditTotal.total t rows + priorOverlap face matched payments +
      elsewhere face (rest c t t) matched payments = CoverageMultiplicity.net face payments

theorem accounting (vs : List (Posting P)) (all : supports b t vs) : law b t vs := by
  intro j duty h rows found hist plain start run
  have eq := PaymentCreditRead.read h t t b j duty rows found hist plain
    (by simp [Moment.before]) start run
  rw [split _ _ _ _ (all j duty h found hist),← Nat.add_assoc] at eq
  have unique := PaymentCreditTotal.observed h t t b j duty rows found hist plain
    (by simp [Moment.before]) run
  refine ⟨fun moment => (unique moment).1,?_⟩
  rw [(unique t).2]
  exact eq

end Obligations.Audit.BatchCounterCredit
