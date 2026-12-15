import Audit.RevisedBalances

namespace Obligations.Audit.RevisedBalances
open Consistency Composition SettlementPaths SettlementSeries SettlementReview
open SettlementBook (allowed exactLedger)
open BalanceHistory (BasisWitness Transition)
open PaymentKnowledge (Archive paid extra later inside)
open Surety (Moment)
variable {I : Type} [DecidableEq I]

def zero : Date := ⟨(),⟨0,0⟩,⟨0,0⟩,()⟩

theorem origin (r : BasisRecord) (s : Date) (ok : Valid (basis r) s) :
    Valid (basis r) zero := by
  apply (eligible_iff _ _).mp
  have h := (eligible_iff _ _).mpr ok
  unfold eligible at *
  simpa only [ok.1,show zero.knownThrough.before zero.cut = false from rfl] using h

noncomputable def selection (r : BasisRecord) (v : Option Nat) : Option (Answer r) :=
  if h : eligible r zero = true ∧ allowed r v = true then
    some (BalanceHistory.chosen r zero v ((eligible_iff ..).mp h.1) h.2).choose
  else none

theorem selected (r : BasisRecord) (s : Date) (v : Option Nat) (ok : Valid (basis r) s)
    (yes : allowed r v = true) :
    ∃ x, selection r v = some x ∧ BasisWitness r s x ∧ (basis r).value x = v := by
  have h : eligible r zero = true ∧ allowed r v = true :=
    ⟨(eligible_iff ..).mpr (origin r s ok),yes⟩
  have q := (BalanceHistory.chosen r zero v ((eligible_iff ..).mp h.1) h.2).choose_spec
  exact ⟨_,dif_pos h,BalanceHistory.unchanged _ _ _ _ q.1,q.2⟩

variable (old : List Receipt) (xs : Archive I) (rs : I → Date → BasisRecord)
  (choose : Policy I) (a : Date)

def permitted := ∀ i s, inside a s → allowed (rs i s) (debt rs choose i s) = true

theorem build (ok : ready old xs rs a) (yes : permitted rs choose a) :
    ∃ out, Witness (model old xs rs choose) a out ∧ ∀ i s, inside a s →
      original (rs i s) (paid xs s i) (debt rs choose i s) (out i s) =
        selection (rs i s) (debt rs choose i s) := by
  have each (i : I) (s : Date) : ∃ out, inside a s →
      Witness (assessmentModel (rs i s) (paid xs s i) (debt rs choose i s)) s out ∧
      original (rs i s) (paid xs s i) (debt rs choose i s) out = selection (rs i s) (debt rs choose i s) ∧
      out.1 = ledger (debt rs choose i s) (paid xs s i) := by
    by_cases h : inside a s
    · have adm := ok.2.2 i s h
      obtain ⟨x,hit,w,eq⟩ := selected _ _ _ adm (yes i s h)
      obtain ⟨out,sol,kept,_⟩ := preserve_basis _ (paid xs s i) _ _ adm x w eq
      exact ⟨out,fun _ => ⟨sol,kept.trans hit.symm,exactLedger _ _ _ _ _ sol⟩⟩
    exact ⟨(openLedger,fun _ => none),fun on => False.elim (h on)⟩
  let out : Outputs xs rs choose := fun i s => (each i s).choose
  have atCut (i : I) (s : Date) (h : inside a s) :
      Witness (assessmentModel (rs i s) (paid xs s i) (debt rs choose i s)) s (out i s) ∧
      original (rs i s) (paid xs s i) (debt rs choose i s) (out i s) =
        selection (rs i s) (debt rs choose i s) ∧
      (out i s).1 = ledger (debt rs choose i s) (paid xs s i) := (each i s).choose_spec h
  refine ⟨out,(Family.witness_iff ..).mpr
    ⟨⟨⟨fun i r => selection r (choose i r),fun i s h => (atCut i s h).2.1⟩,?_⟩,
      fun p h => (atCut p.1 p.2 h).1⟩,fun i s h => (atCut i s h).2.1⟩
  intro i s t hs ht le
  change reconciled _ _ _ _ _ (out i s).1 (out i t).1
  rw [(atCut i s hs).2.2,(atCut i t ht).2.2,
    ← PaymentKnowledge.balance old xs s t (PaymentKnowledge.earlier old xs t a ok.2.1 ht.1) le i]
  exact reconcile _ ht.2 _ _ _ _

theorem exact (ok : ready old xs rs a) :
    (∃ out, Witness (model old xs rs choose) a out) ↔ permitted rs choose a := by
  constructor
  · rintro ⟨out,w⟩ i s h
    exact (SettlementBook.one _ _ _ _ (ok.2.2 i s h)).mpr
      ⟨_,atDate old xs rs choose a out w i s h⟩
  intro yes
  obtain ⟨out,w,_⟩ := build old xs rs choose a ok yes
  exact ⟨out,w⟩

end Obligations.Audit.RevisedBalances
