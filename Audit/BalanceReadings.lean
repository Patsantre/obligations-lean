import Audit.BalanceHistory
import Audit.SettlementReadings

namespace Obligations.Audit.BalanceReadings
open Consistency Composition BalanceHistory SettlementPaths SettlementSeries SettlementReview
open SettlementReadings
open Penalty (MinimumUnitReading)

variable {I : Type} [DecidableEq I] (rs : I → SettlementReview.Record)
  (s t : MinimumUnitReading)

/-- За пределами снижения неустойки сохраняем полный исход источника,
в том числе все три доли, даже если банк получил бы ту же сумму. -/
def same : (r : SettlementReview.Record) → Answer (under s r) → Answer (under t r) → Prop
  | .award h b, x, y => atMinimum (.award h b) ≠ true → x = y
  | .filed _, x, y => x = y
  | .loss _, x, y => x = y
  | .charge _, x, y => x = y

theorem changeOne (r : SettlementReview.Record) (a : Date)
    (ok : SettlementPaths.Valid (basis (under s r)) a)
    (x : Answer (under s r)) (w : BasisWitness (under s r) a x) :
    ∃ y, BasisWitness (under t r) a y ∧ same s t r x y ∧
      (basis (under t r)).value y = translate t r ((basis (under s r)).value x) := by
  cases r with
  | award h reading =>
    let r := SettlementReview.Record.award h reading
    let n := (basis (under s r)).value x
    have allowed : SettlementBook.allowed (under s r) n = true := by
      have eq : (basis (under s r)).value x = n := rfl
      generalize n = v at eq ⊢
      cases v with
      | none => exact gap_of_none _ _ _ w eq
      | some d => exact (fits_iff _ d _ ok).mpr ⟨x,w,eq⟩
    have ok' := (eligible_iff (under t r) a).mp
      ((sameFacts r a t s).trans ((eligible_iff _ _).mpr ok))
    obtain ⟨y,hy,eq⟩ := chosen _ _ _ ok' (transfer r s t n allowed).1
    refine ⟨y,hy,?_,eq⟩
    intro outside
    change n = y
    change y = translate t r n at eq
    rw [eq]
    simp [translate,outside]
  | filed _ | loss _ | charge _ => exact ⟨x,w,rfl,rfl⟩

theorem recover (r : SettlementReview.Record) (a : Date) (paid : Nat) (n : Option Nat)
    (out) (w : Witness (assessmentModel r paid n) a out) :
    ∃ x, BasisWitness r a x ∧ (basis r).value x = n ∧ original r paid n out = some x := by
  have v : Witness (RegistryModel.model (applications r paid n) (SettlementPaths.Valid (basis r)))
      a out := ⟨w.1.1,w.2⟩
  have on : (applications r paid n .basis).applies a := by
    cases n <;> first | exact rfl | exact trivial
  obtain ⟨x,eq,h,e⟩ := RegistryModel.projection _ _ _ _ v .basis on
  have atOpen := w.1.2.1
  cases n <;> exact ⟨x,h,(e .opening _ rfl).symm.trans atOpen,eq⟩

variable (old : List Receipt) (xs : File I) (a : Date) (n : I → Option Nat)

theorem compare (ok : BalanceHistory.Valid old xs (records rs s) a)
    (out) (w : Witness (BalanceHistory.model old xs (records rs s) n) a out) :
    let m := choices rs n t
    ∃ other, Witness (BalanceHistory.model old xs (records rs t) m) a other ∧
      choices rs m s = n ∧
      ∀ i u, a.cut.before u = false →
        (atMinimum (rs i) ≠ true → (out i u).1 = (other i u).1) ∧
        ∃ x y, same s t (rs i) x y ∧
          original (records rs s i) (cash xs i u) (n i) (out i u) = some x ∧
          original (records rs t i) (cash xs i u) (m i) (other i u) = some y := by
  have now : a.cut.before a.cut = false := by simp [Surety.Moment.before]
  have ok' : BalanceHistory.Valid old xs (records rs t) a := by
    refine ⟨ok.1,ok.2.1,fun i u past => ?_⟩
    exact (eligible_iff _ _).mp ((sameFacts (rs i) _ t s).trans
      ((eligible_iff _ _).mpr (ok.2.2 i u past)))
  obtain ⟨x,hx⟩ := Classical.axiomOfChoice fun i => recover _ _ _ _ _
    (localResult old xs _ n a out w i a.cut now)
  obtain ⟨y,hy⟩ := Classical.axiomOfChoice fun i =>
    changeOne s t (rs i) _ (ok.2.2 i _ now) (x i) (hx i).1
  obtain ⟨other,v,kept⟩ := build old xs _ (choices rs n t) a ok' y
    (fun i => (hy i).1) (fun i => (hy i).2.2.trans (congrArg (translate t (rs i)) (hx i).2.1))
  refine ⟨other,v,?_,?_⟩
  · funext i
    exact (transfer (rs i) s t (n i) ((BalanceHistory.exact old xs _ n a ok).mp ⟨out,w⟩ i)).2
  · intro i u past
    have stable := ((Family.witness_iff ..).mp w).1.2 i u a.cut past now
    refine ⟨?_,x i,y i,(hy i).2.1,stable.trans (hx i).2.2,kept i u past⟩
    intro outside
    rw [determined old xs _ _ a out w i u past,determined old xs _ _ a other v i u past]
    simp [schedule,choices,translate,outside]

/-- Пробел книги остаётся пробелом даже после поступления денег.
Реконструкция отдельно ведёт погашение единицы и избыток. -/
theorem minimum (ok : BalanceHistory.Valid old xs (records rs .bookGap) a)
    (out) (w : Witness (BalanceHistory.model old xs (records rs .bookGap) n) a out)
    (other) (v : Witness (BalanceHistory.model old xs (records rs .keepMinimum)
      (choices rs n .keepMinimum)) a other) (i : I) (atMin : atMinimum (rs i) = true)
    (u : Surety.Moment) (past : a.cut.before u = false) :
    (out i u).1 = openLedger ∧ (other i u).1 = result 1 (cash xs i u) := by
  have eq := (boundary (rs i) .bookGap (n i) atMin).mp
    ((BalanceHistory.exact old xs _ n a ok).mp ⟨out,w⟩ i)
  have no : n i = none := by simpa [translate,atMin] using eq
  rw [determined old xs _ _ a out w i u past,determined old xs _ _ a other v i u past]
  simp [schedule,choices,translate,atMin,no,ledger]

theorem difference (ok : BalanceHistory.Valid old xs (records rs .bookGap) a)
    (out) (w : Witness (BalanceHistory.model old xs (records rs .bookGap) n) a out) :
    ∃ other, Witness (BalanceHistory.model old xs (records rs .keepMinimum)
      (choices rs n .keepMinimum)) a other ∧
      ∀ i u, a.cut.before u = false →
        ((out i u).1 ≠ (other i u).1 ↔ atMinimum (rs i) = true) := by
  obtain ⟨other,v,_,agree⟩ := compare rs .bookGap .keepMinimum old xs a n ok out w
  refine ⟨other,v,?_⟩
  intro i u past
  constructor
  · intro neq
    exact Classical.byContradiction fun h => neq ((agree i u past).1 h)
  · intro h eq
    obtain ⟨left,right⟩ := minimum rs old xs a n ok out w other v i h u past
    rw [left,right] at eq
    have impossible := congrFun eq Field.opening
    contradiction

end Obligations.Audit.BalanceReadings
