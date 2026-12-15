import Audit.PaymentKnowledgeHistory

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

theorem exact (ok : ready old xs rs a) :
    (∃ out, Witness (history old xs rs n) a out) ↔ ∀ i, allowed (rs i) (n i) = true := by
  constructor
  · rintro ⟨out,w⟩ i
    exact (SettlementBook.one _ _ _ a (ok.2.2 i)).mpr
      ⟨_,atDate old xs rs n a out w i a (self a ok.1)⟩
  intro allowedAll
  obtain ⟨x,h⟩ := Classical.axiomOfChoice fun i =>
    chosen (rs i) a (n i) (ok.2.2 i) (allowedAll i)
  obtain ⟨out,w,_⟩ := build old xs rs n a ok x (fun i => (h i).1) (fun i => (h i).2)
  exact ⟨out,w⟩

def check (ids : List I) := BalanceHistory.check old (archive xs a.knownThrough) rs n a ids

theorem check_iff (ids : List I) (cover : ∀ i, i ∈ ids) :
    check old xs rs n a ids = true ↔ ready old xs rs a ∧
      ∃ out, Witness (history old xs rs n) a out := by
  rw [check,BalanceHistory.check_iff _ _ _ _ _ _ cover]
  constructor
  · rintro ⟨ok,w⟩
    have current : ready old xs rs a :=
      ⟨ok.1,ok.2.1,fun i => ok.2.2 i a.cut (by simp [Moment.before])⟩
    exact ⟨current,(exact _ _ _ _ _ current).mpr ((BalanceHistory.exact _ _ _ _ _ ok).mp w)⟩
  rintro ⟨ok,w⟩
  have base : BalanceHistory.Valid old (archive xs a.knownThrough) rs a :=
    ⟨ok.1,ok.2.1,fun i => atEarlier (rs i) a (ok.2.2 i)⟩
  exact ⟨base,(BalanceHistory.exact _ _ _ _ _ base).mpr ((exact _ _ _ _ _ ok).mp w)⟩

theorem uniform (base : ∀ i, SettlementPaths.Valid (basis (rs i)) a) :
    ∃ choice : I → Option Nat, ∃ x : ∀ i, Answer (rs i),
      (∀ i, choice i = none ↔ missing (rs i) = true) ∧
      ∀ prior docs t, ready prior docs rs t → ∃ out,
        Witness (history prior docs rs choice) t out ∧
        ∀ i s, inside t s →
          original (rs i) (paid docs s i) (choice i) (out i s) = some (x i) := by
  obtain ⟨choice,h⟩ := Classical.axiomOfChoice fun i => SettlementReview.uniform (rs i) 0 a (base i)
  obtain ⟨x,q⟩ := Classical.axiomOfChoice fun i =>
    chosen (rs i) a (choice i) (base i)
      ((SettlementBook.one _ _ 0 _ (base i)).mpr ((h i).1 a (base i)))
  exact ⟨choice,x,fun i => (h i).2,fun prior docs t ok =>
    build prior docs rs choice t ok x
      (fun i => BalanceHistory.unchanged _ _ _ _ (q i).1) (fun i => (q i).2)⟩

theorem joint (base : ∀ i, SettlementPaths.Valid (basis (rs i)) a) :
    ∃ choice : I → Option Nat, (∀ i, choice i = none ↔ missing (rs i) = true) ∧
      ∀ prior docs, JointlyRealizable (history prior docs rs choice) := by
  obtain ⟨choice,_,gap,all⟩ := uniform rs a base
  refine ⟨choice,gap,?_⟩
  intro prior docs t ok
  obtain ⟨out,w,_⟩ := all prior docs t ok
  exact ⟨out,w⟩

end Obligations.Audit.PaymentKnowledge
