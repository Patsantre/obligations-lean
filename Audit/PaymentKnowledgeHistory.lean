import Audit.PaymentKnowledge

namespace Obligations.Audit.PaymentKnowledge
open Consistency Composition DocumentArchive BalanceHistory SettlementPaths SettlementSeries
open SettlementDocuments (Separate)
open Surety (Moment)
open DatedObservations (le_trans)
variable {I : Type} [DecidableEq I]
open SettlementReview
open SettlementBook (allowed exactLedger)
variable (old : List Receipt) (xs : Archive I) (rs : I → SettlementReview.Record)
  (n : I → Option Nat) (a : Date)

def inside (s : Date) := later s a ∧ s.knownThrough.before s.cut = false

def ready := a.knownThrough.before a.cut = false ∧ valid old xs a ∧
  ∀ i, SettlementPaths.Valid (basis (rs i)) a

theorem self (clock : a.knownThrough.before a.cut = false) : inside a a :=
  ⟨by simp [later,Moment.before],clock⟩

theorem available (ok : ready old xs rs a) (i : I) (s : Date) (le : inside a s) :
    SettlementPaths.Valid (basis (rs i)) s := by
  apply (eligible_iff _ _).mp
  have before := (eligible_iff _ _).mpr (ok.2.2 i)
  unfold eligible at *
  simpa only [le.2,ok.1] using before

abbrev Outputs := (i : I) → (s : Date) →
  RegistryModel.Result (applications (rs i) (paid xs s i) (n i))

def parts (p : I × Date) : Family.Part Unit Unit (Outputs xs rs n) :=
  let i := p.1
  let s := p.2
  let m := assessmentModel (rs i) (paid xs s i) (n i)
  {Family.part m Projection.identity (fun out => out i s) with
    applies := fun t => inside t s
    localModel := {m with
      admissible := fun _ => m.admissible s
      possible := fun _ => m.possible s
      derives := fun _ => m.derives s
      gap := fun _ => m.gap s}}

def linked (out : Outputs xs rs n) :=
  ∀ i s t, inside a s → inside a t →
    original (rs i) (paid xs s i) (n i) (out i s) =
      original (rs i) (paid xs t i) (n i) (out i t) ∧
    (later s t → Transition t (extra xs s t i) (out i s).1 (out i t).1)

def history := Family.model (parts xs rs n) (ready old xs rs) (linked xs rs n)

theorem atDate (out : Outputs xs rs n) (w : Witness (history old xs rs n) a out)
    (i : I) (s : Date) (past : inside a s) :
    Witness (assessmentModel (rs i) (paid xs s i) (n i)) s (out i s) :=
  ((Family.witness_iff ..).mp w).2 (i,s) past

theorem determined (out : Outputs xs rs n) (w : Witness (history old xs rs n) a out)
    (i : I) (s : Date) (past : inside a s) : (out i s).1 = ledger (n i) (paid xs s i) :=
  exactLedger _ _ _ _ _ (atDate old xs rs n a out w i s past)

theorem build (ok : ready old xs rs a) (x : ∀ i, Answer (rs i))
    (base : ∀ i, BasisWitness (rs i) a (x i)) (agree : ∀ i, (basis (rs i)).value (x i) = n i) :
    ∃ out, Witness (history old xs rs n) a out ∧ ∀ i s, inside a s →
      original (rs i) (paid xs s i) (n i) (out i s) = some (x i) := by
  have each (i : I) (s : Date) : ∃ out, inside a s →
      Witness (assessmentModel (rs i) (paid xs s i) (n i)) s out ∧
      original (rs i) (paid xs s i) (n i) out = some (x i) ∧
      out.1 = ledger (n i) (paid xs s i) := by
    by_cases h : inside a s
    · obtain ⟨out,w,kept,_⟩ := preserve_basis (rs i) (paid xs s i) s (n i)
        (available old xs rs a ok i s h) (x i) (BalanceHistory.unchanged _ _ _ _ (base i)) (agree i)
      exact ⟨out,fun _ => ⟨w,kept,exactLedger _ _ _ _ _ w⟩⟩
    exact ⟨(openLedger,fun _ => none),fun yes => False.elim (h yes)⟩
  let out : Outputs xs rs n := fun i s => (each i s).choose
  have spec (i : I) (s : Date) (past : inside a s) :
      Witness (assessmentModel (rs i) (paid xs s i) (n i)) s (out i s) ∧
      original (rs i) (paid xs s i) (n i) (out i s) = some (x i) ∧
      (out i s).1 = ledger (n i) (paid xs s i) := (each i s).choose_spec past
  refine ⟨out,(Family.witness_iff ..).mpr ⟨?_,fun p h => (spec p.1 p.2 h).1⟩,
    fun i s h => (spec i s h).2.1⟩
  intro i s t hs ht
  refine ⟨(spec i s hs).2.1.trans (spec i t ht).2.1.symm,fun le => ?_⟩
  change Transition _ _ (out i s).1 (out i t).1
  rw [(spec i s hs).2.2,(spec i t ht).2.2]
  exact transition old xs s t (earlier old xs t a ok.2.1 ht.1) le ht.2 i _

end Obligations.Audit.PaymentKnowledge
