import Audit.BookRevaluationRun

namespace Obligations.Audit.BookRevaluation
open Consistency Composition PaymentAllocation PaymentComponents DesignatedPayment WireConsistency
open BookWires BookPayments BookReadings WireBook
open Surety (Moment)
variable {K P I B L : Type} {s : Sales K P I} [DecidableEq K] [DecidableEq B]
  (w : Book s B L)
open CurrencyPayment
variable (r : Profile)
variable (f : Side → Clause)
variable [DecidableEq P] (c : BookPayments.Contract) (episode : K)

theorem run_exact (cut previous : Nat) (a : Position) (xs : List (Entry K B L)) (last : Position) :
    run w r f cut previous a xs = .ok last ↔ trace w r f c episode cut previous a xs last := by
  induction xs generalizing previous a with
  | nil =>
    rw [run,trace]
    constructor
    · unfold mark
      cases price : reprice r f a cut with
      | error => intro bad; contradiction
      | ok b =>
        intro eq
        cases eq
        exact ⟨rfl,statements r f (repriced r f price).1⟩
    · rintro ⟨e,_⟩
      rw [mark,e]
      rfl
  | cons x xs ih =>
    rw [run,trace]
    constructor
    · cases e : classify r cut previous x with
      | error => intro bad; contradiction
      | ok o =>
        cases o with
        | none => exact fun valid => .inl ⟨rfl,(ih _ _).mp valid⟩
        | some day =>
          simp only [mark]
          cases price : reprice r f a day with
          | error => intro bad; contradiction
          | ok b =>
            simp only [Except.mapError,Except.bind]
            cases paid : book w r f b (row x day) with
            | error => intro bad; contradiction
            | ok z =>
              intro valid
              exact .inr ⟨day,z,rfl,movement w r f c episode (dated r e).1 price paid,
                (ih _ _).mp valid⟩
    · rintro (⟨e,t⟩ | ⟨day,z,e,⟨b,price,_,paid,_⟩,t⟩)
      · rw [e]
        exact (ih _ _).mpr t
      · simp only [e,mark,price,paid,Except.mapError,Except.bind]
        exact (ih _ _).mpr t

def certified (cut : Nat) (last : Position) :=
  once (w.rows.map Entry.id) = true ∧ trace w r f c episode cut 0 (opening w f) w.rows last

theorem snapshot_exact (cut : Nat) (last : Position) :
    snapshotAt w r f cut = .ok last ↔ certified w r f c episode cut last := by
  unfold snapshotAt certified
  split
  · rename_i e; rw [run_exact w r f c episode]; exact ⟨fun v => ⟨e,v⟩,And.right⟩
  · rename_i e; simp [e]

theorem unique {cut : Nat} {a b : Position}
    (p : certified w r f c episode cut a) (q : certified w r f c episode cut b) : a = b :=
  Except.ok.inj (((snapshot_exact ..).mpr p).symm.trans ((snapshot_exact ..).mpr q))

theorem final_price (cut previous : Nat) (a : Position) (xs : List (Entry K B L)) (last : Position)
    (tr : trace w r f c episode cut previous a xs last) : currencies (s := s) r f last cut := by
  induction xs generalizing previous a with
  | nil => exact tr.2
  | cons x xs ih =>
    rcases tr with ⟨_,tail⟩|⟨_,_,_,_,tail⟩
    · exact ih _ _ tail
    · exact ih _ _ tail

end Obligations.Audit.BookRevaluation
