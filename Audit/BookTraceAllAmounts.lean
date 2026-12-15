import Audit.BookTraceRechoose
namespace Obligations.Audit.BookFill.Intake
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]

namespace OriginTrace
open Origin Versions
variable {Bank : Type} [DecidableEq Bank] (z : Packet Party Bank)
set_option maxHeartbeats 800000
set_option maxRecDepth 8192


open Identity
variable {r : Profile} {I : Type}
variable (src : I → Origin.Source Party r)
local notation "DS" => Sales.Timed.revised (books (original src)) (correction src)
local notation "F" => family DS everywhere
local notation "U" => point (I := Copy src) (P := Party) (r := r)
local notation "Plans" => fun i => planOf (expanded DS i)

local notation "B" => expanded DS
variable (choose : Selection) (f : Question → Reply)

theorem reselect (h : certifiedBy src f) : certifiedBy src (changeLaw choose f) := by
  obtain ⟨y,e,all⟩ := h
  have w := (all U ⟨rfl,rfl⟩).1
  have base : Witness (Portfolio.combined Plans (commonFields DS) (fun u => u = Prod.snd)) U y :=
    ⟨w.1.1.1,w.2⟩
  obtain ⟨old,localW⟩ := (Portfolio.witness_iff ..).mp base
  have before (i : Version (Copy src) Party) : runAt ((B) i) i.2 (y i) :=
    ⟨localW i,w.1.1.2 i⟩
  have move (i : Version (Copy src) Party) :=
    rechoose ((B) i) i.2 choose f (y i) (before i) (e i)
  let z : Portfolio.Answers Plans := fun i => (move i).choose
  have spec (i) := (move i).choose_spec
  have agree : Portfolio.agree Plans (commonFields DS) z := by
    rintro ⟨i,k⟩ ⟨j,l⟩ edge
    have eq : k = l := edge.1
    subst l
    change (planOf ((B) i)).ledger (z i) k = (planOf ((B) j)).ledger (z j) k
    by_cases off : k = .surviving
    · subst k
      have q := same_request ((B) i) i.2 ((B) j) j.2 edge.2
      exact (spec i).2.1.trans ((congrArg (fun u => some (award choose u)) q).trans
        (spec j).2.1.symm)
    exact (unchanged_field _ _ _ _ (spec i).1 (before i) k off).trans
      ((old _ _ edge).trans (unchanged_field _ _ _ _ (before j) (spec j).1 k off))
  have explains : explainsAll DS (changeLaw choose f) z := fun i => (spec i).2.2
  refine ⟨z,explains,?_⟩
  intro a valid
  have hist : a.history = Prod.snd := valid.2
  have runs (i) : runAt ((B) i) (a.history i) (z i) := by
    rw [hist]
    exact (spec i).1
  have joint : Witness (Portfolio.combined Plans (commonFields DS) (fun u => u = Prod.snd)) a z :=
    (Portfolio.witness_iff ..).mpr ⟨agree,fun i => (runs i).1⟩
  refine ⟨⟨⟨⟨joint.1,fun i => (runs i).2⟩,?_⟩,joint.2⟩,?_⟩
  · intro i j q _ eq
    rw [hist] at eq
    exact (explains i q).symm.trans ((congrArg (changeLaw choose f) eq).trans (explains j q))
  intro i q
  refine ⟨?_,((all a valid).2 i q).2⟩
  rw [hist]
  change Sales.Timed.accepted (query ((B) i) i.2 q) (changeLaw choose f (query ((B) i) i.2 q))
  rw [explains i q]
  exact Sales.Timed.answers _ _ _ (spec i).1.1 q

end OriginTrace
end Obligations.Audit.BookFill.Intake
