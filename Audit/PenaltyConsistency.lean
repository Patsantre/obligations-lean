import Obligations.PenaltyJudgment
import Audit.JointComposition

namespace Obligations.Audit.PenaltyConsistency
open Penalty Security CurrencyClause Consistency

def fixed (n : Nat) : Tariff := { fine := n }

private theorem compare_fixed (x y : Nat) : (fixed x).boundedBy (fixed y) = decide (x ≤ y) := by
  change (decide (x * 10000 + 0 * 0 ≤ y * 10000 + 0 * 0) && true) = _
  simp only [Bool.and_true,Nat.zero_mul,Nat.add_zero]
  have order : x * 10000 ≤ y * 10000 ↔ x ≤ y := by omega
  by_cases le : x ≤ y <;> simp [le,order.mpr,show ¬ x ≤ y → ¬ x * 10000 ≤ y * 10000 from fun h v => h (order.mp v)]

structure History (K P : Type) where
  incident : Incident K P
  clause : Clause K
  agreed : Nat
  statutory : Nat
  statuteApplies : Bool
  mayIncrease : Bool
  fixedClause : clause.tariff = fixed agreed

def applicable [DecidableEq K] (h : History K P) : Bool :=
  h.clause.form != .oral && h.clause.agreedForThisBreach && h.clause.otherwiseValid &&
  decide (h.clause.debtId = h.incident.debtId) && (match h.incident.basis with
    | .contract => h.clause.forContract
    | .restitution => h.clause.forRestitution)

private def statute (h : History K P) : Statutory := ⟨fixed h.statutory,h.mayIncrease⟩
private def source [DecidableEq K] (h : History K P) :=
  if applicable h && h.mayIncrease && decide (h.statutory < h.agreed)
  then Origin.increasedStatute else Origin.statute

private def sumDue [DecidableEq K] (h : History K P) :=
  if applicable h && h.mayIncrease then max h.statutory h.agreed else h.statutory

private theorem recognizes [DecidableEq K] (h : History K P) :
    h.clause.instrument.recognizes h.incident.debtId h.incident.basis = applicable h := by
  cases b : h.incident.basis <;> simp [Clause.instrument,Instrument.recognizes,applicable,b,beq_iff_eq]

theorem selected_fixed [DecidableEq K] (h : History K P) :
    select h.incident.debtId h.incident.basis (some (statute h)) (some h.clause) =
      .ok (some ⟨source h,fixed (sumDue h)⟩) := by
  cases valid : applicable h <;> cases allowed : h.mayIncrease <;>
    by_cases small : h.agreed ≤ h.statutory <;>
    simp [select,Option.bind,recognizes,valid,statute,h.fixedClause,compare_fixed,source,sumDue,
      allowed,small,Nat.not_lt_of_ge,Nat.le_of_not_ge,Nat.lt_of_not_ge,
      Nat.max_eq_left,Nat.max_eq_right,bind,Except.bind,pure,Except.pure] at * <;> omega

private theorem quote_fixed (n : Nat) :
    (Nominal.reduced (n * 10000) 10000 (by decide)).quote .one .exact = .ok n := by
  have gcd : Nat.gcd (n*10000) 10000 = 10000 := by
    simp
  simp [Nominal.quote,Nominal.reduced,Rate.quote,Rate.one,gcd,Nat.mod_one,Nat.mul_div_cancel _ (by decide : 0 < 10000)]

inductive Finding where
  | source (selected : Except Penalty.Issue (Option Selected))
  | liability (accrued : Except Penalty.Issue (Option Accrued))

variable [DecidableEq K]

private def law (h : History K P) := if h.statuteApplies then some (statute h) else none

private def sanction (h : History K P) : Option Accrued :=
  if h.statuteApplies then some ⟨source h,sumDue h⟩
  else if applicable h then some ⟨.contract,h.agreed⟩ else none

private def chosen (a : Accrued) : Selected := ⟨a.origin,fixed a.amount⟩

private theorem selection (h : History K P) :
    select h.incident.debtId h.incident.basis (law h) (some h.clause) =
      .ok ((sanction h).map chosen) := by
  cases applies : h.statuteApplies with
  | true => simpa [law,sanction,applies,chosen] using selected_fixed h
  | false =>
    cases valid : applicable h <;> simp [law,sanction,applies,select,Option.bind,recognizes,valid,
      chosen,h.fixedClause,pure,Except.pure]

def model : Model (History K P) Unit Unit Unit Finding (Option Accrued) where
  admissible a := a.knownThrough.before a.cut = false ∧
    (∃ base, a.history.incident.breachOn a.cut.day = some base) ∧
    a.history.incident.responsibleOn a.cut.day = .liable
  possible a o := o = sanction a.history ∧ (a.history.statuteApplies = true →
    ∃ charge, o = some charge ∧ a.history.statutory ≤ charge.amount)
  derives a _ _ f := let h := a.history
    match f with
    | .source result => result = select h.incident.debtId h.incident.basis (law h) (some h.clause)
    | .liability result => result = h.incident.accrued (law h) (some h.clause)
        ⟨a.cut.day,none⟩ a.cut.day .exact
  satisfies o _ f := match f with
    | .source result => result = .ok (o.map chosen)
    | .liability result => result = .ok o
  gap _ _ := False

theorem penalty_realizable : JointlyRealizable (model (K := K) (P := P)) := by
  intro a valid
  let h := a.history
  let day := a.cut.day
  obtain ⟨_,⟨base,breach⟩,liable⟩ := valid
  refine ⟨sanction h,⟨rfl,?_⟩,?_⟩
  · intro applies
    change h.statuteApplies = true at applies
    refine ⟨⟨source h,sumDue h⟩,by simp [sanction,applies],?_⟩
    change h.statutory ≤ sumDue h
    unfold sumDue; split <;> omega
  · intro _ _ f proof
    cases f with
    | source r => exact proof.trans (selection _)
    | liability r =>
      subst r
      change h.incident.accrued (law h) (some h.clause) ⟨day,none⟩ day .exact = .ok (sanction h)
      cases present : sanction h with
      | none => simp [Incident.accrued,selection,present,bind,Except.bind,pure,Except.pure]
      | some v =>
        have bound := h.incident.fixedOnDay v.origin v.amount day base breach liable
        simp [Incident.accrued,selection,present,chosen,fixed,bound,Bounds.amount,quote_fixed,
          Except.mapError,bind,Except.bind,pure,Except.pure]

/-- Расчёт фиксированного штрафа за указанный день по закону и соглашению. -/
def History.accrualOn (h : History K P) (day : Nat) :=
  h.incident.accrued (law h) (some h.clause) ⟨day,none⟩ day .exact

theorem accrual_witness_iff (a : Assessment (History K P) Unit) (valid : model.admissible a)
    (o : Option Accrued) :
    Composition.Witness model a o ↔
      a.history.accrualOn a.cut.day = .ok o := by
  constructor
  · intro w
    exact w.2 () () (.liability _) rfl
  · intro computed
    obtain ⟨actual,w⟩ := penalty_realizable a valid
    have result : a.history.accrualOn a.cut.day = .ok actual := w.2 () () (.liability _) rfl
    rw [computed] at result
    cases result
    exact w

theorem penalty_compatible : Compatible (model (K := K) (P := P)) :=
  joint_implies_compatible _ penalty_realizable

/-- Суд установил основания для рассмотрения вопроса о снижении. Для любой
начисленной суммы и любого применимого нижнего предела проверяем,
существует ли допустимое решение, и где книга оставляет пробел. -/
theorem award_exists_or_gap (a : Accrued) (f : Findings) (floor : Nat)
    (grounds : f.review a.origin = .mayReduce) (reading : MinimumUnitReading) :
    (a.amount = 1 ∧ floor = 0 ∧ reading = .bookGap ∧
      decideAmount a none f (some 1) floor reading = .error .minimumUnitUnresolved) ∨
    ∃ award, decideAmount a none f (some award) floor reading = .ok ⟨a.amount,a.amount,award⟩ ∧
      min a.amount floor ≤ award ∧ award ≤ a.amount ∧ (0 < a.amount → 0 < award) := by
  by_cases zero : a.amount = 0
  · right; exact ⟨0,by simp [decideAmount,zero,Option.any,bind,Except.bind,pure,Except.pure],by omega⟩
  by_cases minimal : a.amount = 1 ∧ floor = 0
  · obtain ⟨one,rfl⟩ := minimal
    cases reading with
    | bookGap =>
      exact Or.inl ⟨one,rfl,rfl,by simp [decideAmount,one,grounds,Option.any,bind,Except.bind,pure,Except.pure]⟩
    | keepMinimum =>
      exact Or.inr ⟨1,by simp [decideAmount,one,grounds,Option.any,bind,Except.bind,pure,Except.pure],by omega⟩
  · right
    let award := max 1 (min a.amount floor)
    have lower : min a.amount floor ≤ award := Nat.le_max_right _ _
    have upper : award ≤ a.amount := by dsimp [award]; omega
    have positive : 0 < award := by dsimp [award]; omega
    have strict : floor < a.amount → award < a.amount := by dsimp [award]; omega
    refine ⟨award,?_,lower,upper,fun _ => positive⟩
    simp [decideAmount,zero,minimal,grounds,Nat.ne_of_gt positive,Nat.not_lt_of_ge upper,
      Nat.not_lt_of_ge lower,bind,Except.bind,pure,Except.pure]
    omega

theorem no_book_award_at_minimum (origin : Origin) (f : Findings) (grounds : f.review origin = .mayReduce)
    (proposed : Option Nat) (decision : Decision) :
    decideAmount ⟨origin,1⟩ none f proposed 0 .bookGap ≠ .ok decision := by
  cases proposed with
  | none => simp [decideAmount,grounds,Option.any,bind,Except.bind,pure,Except.pure]
  | some amount =>
    by_cases one : amount = 1 <;> simp [decideAmount,grounds,Option.any,one,bind,Except.bind,pure,Except.pure]
    all_goals decide

structure CourtHistory where
  accrued : Accrued
  findings : Findings
  floor : Nat

/-- Размер, выбранный судом, неизвестен. Исход существует при всех суммах,
а в специальном случае фиксируется открытый вопрос об одной копейке. -/
def court : Model CourtHistory MinimumUnitReading Unit Unit Nat (Option Nat) where
  admissible a := a.knownThrough.before a.cut = false ∧ a.history.findings.review a.history.accrued.origin = .mayReduce
  possible a o := let h := a.history
    match o with
    | none => h.accrued.amount = 1 ∧ h.floor = 0 ∧ a.reading = .bookGap ∧
        decideAmount h.accrued none h.findings (some 1) h.floor a.reading = .error .minimumUnitUnresolved
    | some award => decideAmount h.accrued none h.findings (some award) h.floor a.reading =
        .ok ⟨h.accrued.amount,h.accrued.amount,award⟩ ∧ min h.accrued.amount h.floor ≤ award ∧
        award ≤ h.accrued.amount ∧ (0 < h.accrued.amount → 0 < award)
  derives a _ _ lower := lower ≤ min a.history.accrued.amount a.history.floor
  satisfies o _ lower := match o with
    | some award => lower ≤ award
    | none => lower = 0
  gap a _ := a.history.accrued.amount = 1 ∧ a.history.floor = 0 ∧ a.reading = .bookGap

theorem court_realizable : JointlyRealizable court := by
  intro a valid
  rcases award_exists_or_gap _ _ _ valid.2 a.reading with missing | ⟨n,ok,bounds⟩
  · refine ⟨none,missing,?_⟩
    intro _ _ lower bound
    change lower ≤ min a.history.accrued.amount a.history.floor at bound
    simp [missing.2.1] at bound
    exact bound
  · exact ⟨some n,⟨ok,bounds⟩,fun _ _ _ h => Nat.le_trans h bounds.1⟩

theorem accrued_to_award (a : Assessment (History K P) Unit) (valid : model.admissible a)
    (v : Accrued) (present : sanction a.history = some v) (f : Findings)
    (grounds : f.review v.origin = .mayReduce) (floor : Nat) (r : MinimumUnitReading) :
    a.history.incident.accrued (law a.history) (some a.history.clause) ⟨a.cut.day,none⟩ a.cut.day =
        .ok (some v) ∧
    ∃ outcome, court.possible ⟨⟨v,f,floor⟩,a.cut,a.knownThrough,r⟩ outcome := by
  obtain ⟨o,possible,all⟩ := penalty_realizable a valid
  have booked := all () () (.liability _) rfl
  change a.history.incident.accrued (law a.history) (some a.history.clause) ⟨a.cut.day,none⟩ a.cut.day = .ok o at booked
  rw [possible.1,present] at booked
  exact ⟨booked, (court_realizable ⟨⟨v,f,floor⟩,a.cut,a.knownThrough,r⟩
    ⟨valid.1,grounds⟩).imp fun _ h => h.1⟩

theorem court_compatible : Compatible court := joint_implies_compatible _ court_realizable

theorem decideAmount_ordered (a : Accrued) (c : Option Contribution404) (f : Findings)
    (award : Option Nat) (floor : Nat) (reading : MinimumUnitReading) (d : Decision)
    (result : decideAmount a c f award floor reading = .ok d) : d.orderedAmounts = true := by
  unfold decideAmount at result
  cases c <;> simp only [bind,Except.bind,pure,Except.pure,throw,MonadExceptOf.throw] at result
  all_goals repeat' first | split at result | contradiction
  all_goals cases result <;> simp_all [Decision.orderedAmounts] <;> omega

end Obligations.Audit.PenaltyConsistency
