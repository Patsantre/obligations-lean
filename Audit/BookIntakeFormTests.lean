import Audit.BookIntakeTotal
namespace Obligations.Audit.BookFill.Intake
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]


namespace Examples
open Desk
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

def paperwork (i : Nat × Bool) := Desk.input (strip (series i)) 0

theorem originals (i : Nat × Bool) : describes (paperwork i) (strip (series i)) := by
  refine ⟨rfl,?_,(checked_pair i.1 17 17 i.2).till⟩
  obtain ⟨n,b⟩ := i
  cases b <;> rfl

theorem original_series : solution paperwork (locked false) sarbash :=
  ⟨strip ∘ series,originals,rawInfinite105⟩

theorem original_conflict : ¬solution paperwork (locked true) sarbash := by
  rintro ⟨ps,same,h⟩
  have eq : ps = strip ∘ series := by
    funext i
    exact Option.some.inj (((Desk.read_exact _ _).mpr (same i)).symm.trans
      ((Desk.read_exact _ _).mpr (originals i)))
  exact rawLocked (eq ▸ h)

theorem any_request (a b : Nat × Bool) : test paperwork (locked false) sarbash a b = true :=
  (total _ _ _).mp original_series a b

@[noinline] def beyond (t : Ticket String Nat) : Ticket String Nat :=
  ⟨t.goods,t.office,t.standard,t.source,t.sales,t.file,t.cash,t.refusal,t.file.wires.rows.length⟩

theorem beyond_eq (t : Ticket String Nat) : beyond t = {t with index := t.file.wires.rows.length} := rfl

def missing (i : Nat × Bool) :=
  let z := paperwork i
  z.replaceTill (beyond z.till)

theorem out_of_range (i : Nat × Bool) : readForm (missing i) = none := by
  unfold readForm
  have absent : Desk.assemble (missing i).till = none := by
    unfold Desk.assemble
    have e : (missing i).till.file.wires.rows.get? (missing i).till.index = none :=
      List.get?_eq_none.mpr (Nat.le_refl _)
    rw [e]
  rw [absent]

theorem missing_rejected : ¬solution missing (locked false) sarbash := by
  intro ok
  have h := (total _ _ _).mp ok (15,false) (15,false)
  simp [test,out_of_range] at h

end Examples
end Obligations.Audit.BookFill.Intake
