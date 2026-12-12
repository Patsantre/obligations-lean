import Audit.BalanceHistory

namespace Obligations.Audit.SharedBalances
open Consistency Composition BalanceHistory SettlementPaths SettlementSeries Paragraphs
open Surety (Moment)

variable {H R N C F O I : Type} [DecidableEq I] (m : Model H R N C F O)
  (old : List Receipt) (xs : File I) (split : O → I → Option Nat)

def clock (a : Assessment H R) : Date := ⟨(),a.cut,a.knownThrough,()⟩

abbrev Rows (I : Type) := I → Moment → Ledger

/-- Все требования получают суммы из одного исхода источника.
Дата среза ограничивает как видимые документы, так и выдачу результатов. -/
def rows (x : O) (a : Assessment H R) : Rows I :=
  fun i t => if a.cut.before t = false then schedule xs (split x) i t else SettlementReview.openLedger

def valid (a : Assessment H R) :=
  m.admissible a ∧ a.knownThrough.before a.cut = false ∧ DocumentArchive.Valid old xs a.cut

def model : Model H R N C F (O × Rows I) where
  admissible := valid m old xs
  possible a out := m.possible a out.1 ∧ out.2 = rows xs split out.1 a ∧
    Linked xs (clock a) out.2 ∧
    ∀ i t, a.cut.before t = false →
      Transition (onDate (clock a) t) (cash xs i t) (ledger (split out.1 i) 0) (out.2 i t)
  derives := m.derives
  satisfies out := m.satisfies out.1
  gap := m.gap

variable (a : Assessment H R)

theorem lift (ok : valid m old xs a) (x : O) (w : Witness m a x) :
    Witness (model m old xs split) a (x,rows xs split x a) := by
  refine ⟨⟨w.1,rfl,?_,?_⟩,w.2⟩
  · intro i s t past le
    have earlier := DatedObservations.le_trans le past
    have eq := splitCash old xs i s t (DocumentArchive.prior _ _ _ ok.2.2 t past) le
    change a.cut.before t = false at past
    change a.cut.before s = false at earlier
    simp only [rows,if_pos past,if_pos earlier,schedule]
    rw [← eq]
    exact transition _ (DatedObservations.le_trans past ok.2.1) _ _ _
  · intro i t past
    simp only [rows,if_pos past,schedule]
    simpa only [Nat.zero_add] using transition (onDate (clock a) t)
      (DatedObservations.le_trans past ok.2.1) (split x i) 0 (cash xs i t)

theorem exact (ok : valid m old xs a) (x : O) (ys : Rows I) :
    Witness (model m old xs split) a (x,ys) ↔ Witness m a x ∧ ys = rows xs split x a := by
  constructor
  · intro w
    exact ⟨⟨w.1.1,w.2⟩,w.1.2.1⟩
  · rintro ⟨w,rfl⟩
    exact lift m old xs split a ok x w

theorem joint (base : JointlyRealizable m) : JointlyRealizable (model m old xs split) := by
  intro b ok
  obtain ⟨x,w⟩ := base b ok.1
  exact ⟨_,lift m old xs split b ok x w⟩

theorem registered (p : Paragraph) (args : (entry p).schema.Parameters)
    (values : (instanceAt p args).Outcome → I → Option Nat) :
    JointlyRealizable (model (instanceAt p args).model old xs values) :=
  joint _ old xs values ((instanceAt p args).registered.realizable (entry p).proved)

open SettlementReview

/-- Перенос всего исхода в три применения реестра, включая явный
пробел. Условие на денежную проекцию требуется лишь для данной строки. -/
theorem reconcile (r : SettlementReview.Record) (b : Date)
    (values : Answer r → I → Option Nat) (i : I)
    (same : ∀ x, values x i = (basis r).value x)
    (x : Answer r) (ys : Rows I)
    (ok : Valid (basis r) b)
    (w : Witness (model (instanceAt (basis r).number (basis r).args).model old xs values)
      (atCut (basis r) b) (x,ys))
    (t : Moment) (past : b.cut.before t = false) :
    let n := values x i
    let paid := cash xs i t
    ∃ out, Witness (assessmentModel r paid n) (onDate b t) out ∧
      original r paid n out = some x ∧ out.1 = ys i t := by
  have ht := atEarlier r b ok t past
  have base : BasisWitness r b x := ⟨w.1.1,w.2⟩
  obtain ⟨out,h,keep,_⟩ := preserve_basis r (cash xs i t) (onDate b t) (values x i) ht x
    (unchanged r b _ x base) (same x).symm
  refine ⟨out,h,keep,?_⟩
  rw [SettlementBook.exactLedger _ _ _ _ _ h]
  have eq : ys = rows xs values x (atCut (basis r) b) := w.1.2.1
  rw [eq]
  exact (if_pos past).symm

end Obligations.Audit.SharedBalances
