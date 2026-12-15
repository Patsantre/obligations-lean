import Audit.SetoffPostingConsistency

namespace Obligations.Audit.HeldPosting
open Setoff Discharge Consistency
open Composition (Witness)
open SetoffPostingConsistency (Rule volume other_records_preserved public_volume)
open Surety (Moment)
variable {P : Type} [DecidableEq P]

abbrev Input (P : Type) := Assessment (Book String P × List (Notice P)) Unit

/-- Реконструкция § 4 для указанного приобретателя ограничена одиночным
заявлением. Обычная ветвь сохраняет все прежние истории и выводы. -/
def calculate (holder : Option P) (a : Input P) :=
  match holder with
  | none => evaluate a.history.1 a.history.2 a.knownThrough
  | some who =>
    match a.history.2 with
    | [n] => postAssigned a.history.1 n who a.knownThrough
    | _ => .error .scope

def model (holder : Option P) : Model (Book String P × List (Notice P)) Unit Rule String Nat (Result P) :=
  {SetoffPostingConsistency.model P with
    admissible := fun a => ∃ r, calculate holder a = .ok r
    derives := fun a rule id n => id ∈ a.history.2.eraseDups.map (·.id) ∧ ∃ r,
      calculate holder a = .ok r ∧
      n = match rule with | .entries => 2 * r.applied id | .book => volume id r.book.records}

theorem original : model (P := P) none = SetoffPostingConsistency.model P := rfl

variable (holder : Option P) (a : Input P) (r : Result P)

theorem frame (run : calculate holder a = .ok r) :
    r.PairedToSource a.history.1 a.history.2 ∧ r.asOf = a.knownThrough ∧
      r.book = {a.history.1.throughDate a.knownThrough with records := r.book.records} := by
  cases holder with
  | none =>
    exact ⟨evaluate_paired _ _ _ _ run,evaluate_dated _ _ _ _ run,evaluate_preserves_book _ _ _ _ run⟩
  | some who =>
    unfold calculate at run
    cases e : a.history.2 with
    | nil => simp [e] at run
    | cons n rest =>
      cases rest with
      | cons => simp [e] at run
      | nil =>
        have ok : postAssigned a.history.1 n who a.knownThrough = .ok r := by simpa [e] using run
        exact ⟨postAssigned_paired _ _ _ _ _ ok,postAssigned_frame _ _ _ _ _ ok⟩

theorem witness (run : calculate holder a = .ok r) : Witness (model holder) a r := by
  obtain ⟨pairs,_,context⟩ := frame holder a r run
  refine ⟨⟨pairs,context,other_records_preserved _ _ _ pairs⟩,?_⟩
  intro rule id n law
  obtain ⟨member,q,other,amount⟩ := law
  cases Except.ok.inj (other.symm.trans run)
  cases rule with
  | entries => exact amount
  | book => exact amount.trans (public_volume _ _ _ pairs id member)

theorem realizable : JointlyRealizable (model holder) := by
  rintro input ⟨out,h⟩
  exact ⟨out,witness holder input out h⟩

end Obligations.Audit.HeldPosting
