import Audit.BookPaymentJoint

namespace Obligations.Audit.BookPayments
open Consistency Composition PaymentAllocation PaymentConsistency PaymentDischargeConsistency
open PerformanceTerm DatedPaymentConsistency Paragraphs RegistryIdentity BookReadings
open PartialPerformanceConsistency (partialOffer)
open Surety (Moment)
open PartialPerformanceConsistency (Outcome)
open LocalVariants (validUse)
variable {J : Type} [DecidableEq J]

variable (rs : J → Record) (ok : ready rs) (a : Assessment Unit Profile)
  (dom : Assessment Unit Profile → Prop)

theorem unique_row (i : J × Tag) (x y : Answer (refs rs) (book rs) (index (refs rs) i))
    (wx : Witness (localAt (refs rs) (book rs) (index (refs rs) i)).model
      (inputs (refs rs) (book rs) a (index (refs rs) i)) x)
    (wy : Witness (localAt (refs rs) (book rs) (index (refs rs) i)).model
      (inputs (refs rs) (book rs) a (index (refs rs) i)) y) : x = y := by
  let s := index (refs rs) i
  have f : LocalVariants.fixed (number (refs rs) s) = true := by
    obtain ⟨j,t⟩ := i
    cases t <;> rfl
  have e := LocalVariants.fixed_same _ f ((book rs).args s) _
    _ _ (correct_inputs _ ok a i rfl).1 wx wy
  obtain ⟨j,t⟩ := i
  cases t <;> exact e

theorem fixed_ledger (vs : J → Side → Outcome) (proof : answers rs vs)
    (out : Result (refs rs) (book rs))
    (w : Witness (registry (refs rs) (plan rs) dom) a out) : out.1 = shared rs vs := by
  have base := ((RegistryIdentity.witness ..).mp w).1
  have reports (j : J) (i : Tag) :
      ∃ x, assigned rs vs (index (refs rs) (j,i)) = some x ∧
        ParagraphFields.extendsReport out.1 ((book rs).write (j,i) x) := by
    obtain ⟨v,e,h,_⟩ := assemble rs ok a vs proof (j,i)
    obtain ⟨y,_,g,ext⟩ := RegistryModel.projection _ _ _ _ base (j,i) rfl
    have same := unique_row rs ok a (j,i) v y h g
    exact ⟨y,e.trans (congrArg some same),ext⟩
  funext k
  obtain ⟨j,k⟩ := k
  obtain ⟨x,e,p⟩ := reports j .allocation
  have m : (rs j).payment.shares = x := Option.some.inj e
  subst x
  have pay : ParagraphFields.extendsReport (fun k => out.1 (j,k))
      (shares (rs j) (rs j).payment.shares) := by
    intro f v h
    apply p (j,f) v
    change (if j = j then shares (rs j) (rs j).payment.shares f else none) = some v
    rw [if_pos rfl,h]
  cases k with
  | credited s => exact pay (.credited s) _ rfl
  | closing s => exact pay (.closing s) _ rfl
  | excess => exact pay .excess _ rfl
  | refusal s =>
    obtain ⟨y,h,g⟩ := reports j (.origin s)
    have z : vs j s = y := Option.some.inj h
    subst y
    apply g (j,.refusal s)
    change (if j = j then offered (rs j) s (vs j s) (.refusal s) else none) = some (vs j s)
    simp [offered]

theorem exact (o : ParagraphFields.Outcome (J × Field) (fun k => Value k.2)) :
    (∃ locals, Witness (registry (refs rs) (plan rs) dom) a (o,locals)) ↔
      ∃ vs, answers rs vs ∧ o = shared rs vs := by
  constructor
  · rintro ⟨locals,h⟩
    obtain ⟨vs,w⟩ := choose rs ok
    exact ⟨vs,w,fixed_ledger rs ok a dom vs w _ h⟩
  · rintro ⟨vs,w,rfl⟩
    obtain ⟨out,h⟩ := registry_joint rs (fun _ => True) (fun _ _ => ok) a trivial
    have e := fixed_ledger rs ok a _ vs w out h
    obtain ⟨o,locals⟩ := out
    change o = _ at e
    subst o
    exact ⟨locals,h⟩

end Obligations.Audit.BookPayments
