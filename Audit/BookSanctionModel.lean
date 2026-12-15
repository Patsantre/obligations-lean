import Audit.BookSanctionLedger

namespace Obligations.Audit.BookSanctions
open Consistency Composition BookPayments BookReadings CourtOffsetConsistency
open CalendarPaymentSanctions CourtInterestSettlement Damages
open Paragraphs
open Surety (Moment)
variable {K P : Type} [DecidableEq K] [DecidableEq P]

structure Result where
  choice : Option Nat
  offsetOnly : Option (Nat × Nat)
  combined : Option AmountsDue

inductive Topic where
  | tariff (i : Fin 28) (applies : i = 1 ∨ i = 2 ∨ i = 3)
  | court
  | offset
  | combined

variable (q : Case K P) (ok : valid q)

def law : Topic → Result → Prop
  | .tariff _ _,_ => Witness PenaltyConsistency.model ((hearing q).tariffAssessment (tariff q))
      (some q.terms.court.accrued)
  | .court,x => Witness PenaltyConsistency.court (hearing q).assessment x.choice
  | .offset,x => match x.choice with
    | none => x.offsetOnly = none
    | some n => ∃ pair, x.offsetOnly = some pair ∧
        Witness (OffsetDamagesConsistency.model K P) (offset q n) pair
  | .combined,x => match x.choice with
    | none => x.combined = none
    | some n => x.combined = some (settled q n) ∧
        jointBalances (hearing q) (file q) n (account q) {} q.terms.relation = .ok (settled q n)

def gap : Topic → Prop
  | .tariff _ _ => False
  | _ => PenaltyConsistency.court.gap (hearing q).assessment ()

def model : Model Unit Profile Topic Topic (Result → Prop) Result where
  admissible a := a = BookReadings.assess (BookPayments.date
    ⟨q.interest.cut,q.interest.knownThrough⟩) q.reading ∧ valid q
  possible _ x := allowed q x.choice
  derives _ n c f := n = c ∧ f = law q n
  satisfies x _ f := f x
  gap _ := gap q

abbrev atDate :=
  BookReadings.assess (BookPayments.date ⟨q.interest.cut,q.interest.knownThrough⟩) q.reading

theorem witness_iff (x : Result) :
    Witness (model q) (atDate q) x ↔ allowed q x.choice ∧ ∀ t, law q t x := by
  constructor
  · exact fun w => ⟨w.1,fun t => w.2 t t _ ⟨rfl,rfl⟩⟩
  · rintro ⟨a,h⟩
    refine ⟨a,?_⟩
    rintro n _ _ ⟨rfl,rfl⟩
    exact h n

theorem extend (choice : Option Nat) :
    (∃ x, Witness (model q) (atDate q) x ∧ x.choice = choice) ↔ allowed q choice := by
  constructor
  · rintro ⟨x,w,rfl⟩
    exact w.1
  · intro a
    cases choice with
    | none =>
      refine ⟨⟨none,none,none⟩,(witness_iff ..).mpr ⟨a,?_⟩,rfl⟩
      intro t
      cases t with
      | tariff => exact tariff_ok q ok
      | court => exact decision _ _ a
      | offset | combined => rfl
    | some n =>
      obtain ⟨pair,w⟩ := OffsetDamagesConsistency.offset_realizable _ (offset_valid q ok n)
      refine ⟨⟨some n,some pair,some (settled q n)⟩,(witness_iff ..).mpr ⟨a,?_⟩,rfl⟩
      intro t
      cases t with
      | tariff => exact tariff_ok q ok
      | court => exact decision _ _ a
      | offset => exact ⟨pair,rfl,w⟩
      | combined => exact ⟨rfl,recompute q ok n⟩

theorem joint : JointlyRealizable (model q) := by
  rintro a ⟨rfl,h⟩
  obtain ⟨n,choice⟩ := exists_choice q h
  obtain ⟨x,w,_⟩ := (extend q h n).mpr choice
  exact ⟨x,w⟩

theorem registered (i : Fin 28) (applies : i = 1 ∨ i = 2 ∨ i = 3) :
    Specializes (PenaltyConsistency.model (K := K) (P := P)) (entry ⟨.security,i⟩).statement ∧
    Specializes PenaltyConsistency.court (entry ⟨.security,4⟩).statement ∧
    Specializes (OffsetDamagesConsistency.model K P) (entry ⟨.liability,2⟩).statement :=
  ⟨tariff_registered _ applies,CourtOffsetConsistency.registered⟩

end Obligations.Audit.BookSanctions
