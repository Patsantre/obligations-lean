import Obligations.IndividualDelivery
import Obligations.Consistency

namespace Obligations.Audit.IndividualThingConsistency
open Damages IndividualDelivery Consistency
open Surety (Moment)

variable [DecidableEq K] [DecidableEq P] [DecidableEq A]

private def claimant (p : PriorityPair K P A) (earlier : Bool) :=
  if earlier then p.first else p.second

private def actionable (p : PriorityPair K P A) (cut : Moment) : Prop :=
  let m := p.first.matter.performance
  let d := m.obligation.duty
  ({m with asOf := cut.day}).MayDemandInKind d.creditor d.debtor d.content

theorem first_iff (p : PriorityPair K P A) (cut known : Moment) (valid : p.supported cut known) :
    p.roster.MayObtain p.first p.give cut known ↔ actionable p cut := by
  obtain ⟨first,_⟩ := p.priority cut known valid
  have mem : p.first ∈ p.roster.claims := by rcases valid.1 with h | h <;> simp [h]
  exact ⟨fun h => h.2.2, fun h => ⟨mem,⟨none,first⟩,h⟩⟩

theorem second_barred (p : PriorityPair K P A) (cut known : Moment) (valid : p.supported cut known) :
    ¬p.roster.MayObtain p.second p.give cut known := by
  obtain ⟨_,second⟩ := p.priority cut known valid
  rintro ⟨_,⟨who,preferred⟩,_⟩
  rw [second] at preferred
  cases preferred

inductive Finding (K P : Type) where
  | assessment (value : Except (IndividualDelivery.Issue K) (Outcome P))
  | mayObtain
  | barred

def model (K P A : Type) [DecidableEq K] [DecidableEq P] [DecidableEq A] :
    Model (PriorityPair K P A) Unit Unit Bool (Finding K P) (P × (Bool → Prop)) where
  admissible a := a.history.supported a.cut a.knownThrough
  possible a o := let p := a.history
    o.1 = p.first.matter.file.ref.creditor ∧ (o.2 true ↔ actionable p a.cut) ∧ ¬o.2 false
  derives a _ early f := let p := a.history
    let c := claimant p early
    match f with
    | .assessment v => v = p.roster.assess c.matter.file.ref p.give a.cut a.knownThrough
    | .mayObtain => p.roster.MayObtain c p.give a.cut a.knownThrough
    | .barred => ¬p.roster.MayObtain c p.give a.cut a.knownThrough
  satisfies o early f := match f with
    | .assessment v => v = .ok (if early then .preferred none else .anotherCreditor)
    | .mayObtain => o.2 early
    | .barred => ¬o.2 early
  gap _ _ := False

theorem thing_realizable : JointlyRealizable (model K P A) := by
  intro a valid
  let p := a.history
  refine ⟨(p.first.matter.file.ref.creditor,fun early => p.roster.MayObtain (claimant p early) p.give a.cut a.knownThrough),
    ⟨rfl,first_iff p _ _ valid,second_barred p _ _ valid⟩,?_⟩
  intro _ early f law
  cases f with
  | assessment v =>
    cases early with
    | false => exact law.trans (p.priority _ _ valid).2
    | true => exact law.trans (p.priority _ _ valid).1
  | mayObtain | barred => exact law

theorem thing_compatible : Compatible (model K P A) := joint_implies_compatible _ thing_realizable

/-- При открытой очередности реестр сохраняет собственную оценку каждого
притязания. Из неё нельзя вывести безусловное право одного из двух на вещь. -/
def openPriority (K P A : Type) [DecidableEq K] [DecidableEq P] [DecidableEq A] :
    Model (PriorityPair K P A) Unit Unit Bool (Finding K P) (Bool → Outcome P) where
  admissible a := a.history.overlapping a.cut a.knownThrough ∧ a.history.roster.filings = []
  possible _ o := ∀ side, o side = .priorityOpen
  derives := (model K P A).derives
  satisfies o side f := match f with
    | .assessment v => v = .ok (o side)
    | .mayObtain => ∃ holder, o side = .preferred holder
    | .barred => ¬ ∃ holder, o side = .preferred holder
  gap _ _ := True

theorem open_priority_realizable : JointlyRealizable (openPriority K P A) := by
  intro a valid
  obtain ⟨first,second⟩ := a.history.open_without_filings _ _ valid.1 valid.2
  refine ⟨fun _ => .priorityOpen,fun _ => rfl,?_⟩
  intro _ side f law
  have status : a.history.roster.assess (claimant a.history side).matter.file.ref a.history.give
      a.cut a.knownThrough = .ok .priorityOpen := by
    cases side
    · exact second
    · exact first
  cases f with
  | assessment _ => exact law.trans status
  | mayObtain =>
    obtain ⟨_,⟨holder,run⟩,_⟩ := law
    rw [status] at run
    cases run
  | barred => rintro ⟨_,eq⟩; contradiction

structure FilingHistory (K P A : Type) where
  pair : PriorityPair K P A
  firstSuit : Option Moment
  secondSuit : Option Moment

private def FilingHistory.priority (h : FilingHistory K P A) (first : Bool) : Outcome P :=
  if first then filingPriority h.firstSuit h.secondSuit else filingPriority h.secondSuit h.firstSuit

def filingsModel (K P A : Type) [DecidableEq K] [DecidableEq P] [DecidableEq A] :
    Model (FilingHistory K P A) Unit Unit Bool (Finding K P) (Bool → Outcome P × Prop) where
  admissible a := let h := a.history; let p := h.pair
    p.overlapping a.cut a.knownThrough ∧
    p.roster.firstFiling p.first.matter.file.ref a.cut a.knownThrough = .ok (h.firstSuit,none) ∧
    p.roster.firstFiling p.second.matter.file.ref a.cut a.knownThrough = .ok (h.secondSuit,none)
  possible a o := ∀ side, let h := a.history; let c := claimant h.pair side
    let m := c.matter.performance
    let d := m.obligation.duty
    (o side).1 = h.priority side ∧ ((o side).2 ↔ (∃ holder, (o side).1 = .preferred holder) ∧
      ({m with asOf := a.cut.day}).MayDemandInKind d.creditor d.debtor d.content)
  derives a _ side f := (model K P A).derives ⟨a.history.pair,a.cut,a.knownThrough,()⟩ () side f
  satisfies o side f := match f with
    | .assessment v => v = .ok (o side).1
    | .mayObtain => (o side).2
    | .barred => ¬(o side).2
  gap a side := a.history.priority side = .priorityOpen

theorem filings_jointly_realizable : JointlyRealizable (filingsModel K P A) := by
  intro a valid
  let h := a.history
  let p := h.pair
  obtain ⟨overlap,first,second⟩ := valid
  change p.overlapping a.cut a.knownThrough at overlap
  obtain ⟨ra,rb⟩ := p.by_filings a.cut a.knownThrough overlap _ _ first second
  have status (side : Bool) : p.roster.assess (claimant p side).matter.file.ref p.give a.cut a.knownThrough =
      .ok (h.priority side) := by cases side <;> first | exact ra | exact rb
  refine ⟨fun side => (h.priority side,p.roster.MayObtain (claimant p side) p.give a.cut a.knownThrough),?_,?_⟩
  · intro side
    refine ⟨rfl,?_,?_⟩
    · rintro ⟨_,⟨holder,run⟩,duty⟩
      have eq := Except.ok.inj ((status side).symm.trans run)
      exact ⟨⟨holder,eq⟩,duty⟩
    · rintro ⟨⟨holder,preferred⟩,duty⟩
      have mem : claimant p side ∈ p.roster.claims := by
        rcases overlap.1 with rows | rows <;> cases side <;> simp [claimant,rows]
      exact ⟨mem,⟨holder,(status side).trans (congrArg Except.ok preferred)⟩,duty⟩
  · intro _ side f law
    cases f with
    | assessment _ => exact law.trans (status side)
    | mayObtain | barred => exact law

/-- Две выписки с теми же значимыми сведениями для каждого покупателя
дают одинаковые решения по вещи. Условия о датах исков переносятся из
первой выписки во вторую по фактам, а не задаются повторно. -/
theorem filing_history_ext (a : Assessment (FilingHistory K P A) Unit)
    (valid : (filingsModel K P A).admissible a) (rows : List (Filing K P))
    (facts : ∀ side (k : FilingFact) (_ : k ≠ .irrelevant),
      let ref := (claimant a.history.pair side).matter.file.ref
      (∃ x ∈ a.history.pair.roster.filings, x.fact ref a.cut a.knownThrough = k) ↔
      (∃ x ∈ rows, x.fact ref a.cut a.knownThrough = k)) :
    let p := a.history.pair
    let r := {p.roster with filings := rows}
    ∀ side, let ref := (claimant p side).matter.file.ref
      r.assess ref p.give a.cut a.knownThrough = p.roster.assess ref p.give a.cut a.knownThrough := by
  let p := a.history.pair
  let q := {p with roster := {p.roster with filings := rows}}
  obtain ⟨overlap,fa,fb⟩ := valid
  have same (side : Bool) := p.roster.firstFiling_ext q.roster (claimant p side).matter.file.ref
    a.cut a.knownThrough (facts side)
  obtain ⟨oldA,oldB⟩ := p.by_filings _ _ overlap _ _ fa fb
  obtain ⟨newA,newB⟩ := q.by_filings _ _ overlap _ _ ((same true).symm.trans fa) ((same false).symm.trans fb)
  dsimp only
  intro side
  cases side
  · exact newB.trans oldB.symm
  · exact newA.trans oldA.symm

/-- Любая выписка, содержащая те же своевременные иски о передаче,
воспроизводит решение по каждому требованию и возможность получить вещь.
Остальные виды обращений и более поздние подачи произвольны. -/
theorem roster_at_cut (r : Roster K P A) (rows : List (Filing K P))
    (give : Right → K → Option A) (pay : K → Nat → PaymentAct) (cut seen : Moment)
    (filings : ∀ (x : Filing K P), x.kind = .delivery → cut.before x.filed = false →
      (x ∈ rows ↔ x ∈ r.filings)) :
    let s := {r with filings := rows}
    (∀ ref, s.assess ref give cut seen = r.assess ref give cut seen) ∧
    (∀ c, s.MayObtain c give cut seen ↔ r.MayObtain c give cut seen) ∧
    ∀ ref, s.money ref cut seen pay = r.money ref cut seen pay := by
  have facts (ref : Ref K P) (k : FilingFact) (important : k ≠ .irrelevant) :
      (∃ x ∈ rows, x.fact ref cut seen = k) ↔ (∃ x ∈ r.filings, x.fact ref cut seen = k) := by
    have relevant (x : Filing K P) (eq : x.fact ref cut seen = k) : x ∈ rows ↔ x ∈ r.filings := by
      by_cases deliver : x.kind = .delivery
      · cases date : cut.before x.filed with
        | false => exact filings x deliver date
        | true => simp [Filing.fact,date] at eq; exact (important eq.symm).elim
      · simp [Filing.fact,deliver] at eq
        exact (important eq.symm).elim
    constructor
    · rintro ⟨x,mem,eq⟩
      exact ⟨x,(relevant x eq).mp mem,eq⟩
    · rintro ⟨x,mem,eq⟩
      exact ⟨x,(relevant x eq).mpr mem,eq⟩
  exact ⟨r.assess_filing_ext rows give cut seen facts,r.mayObtain_filing_ext rows give cut seen facts,fun _ => rfl⟩

/-- Перестановка, построенная обменами соседних записей. Равенство самих
записей не требуется вычислять: требование может содержать функцию. -/
inductive Reordering {α : Type} : List α → List α → Prop
  | refl (xs) : Reordering xs xs
  | cons (x) : Reordering xs ys → Reordering (x :: xs) (x :: ys)
  | swap (x y) (xs) : Reordering (x :: y :: xs) (y :: x :: xs)
  | trans : Reordering xs ys → Reordering ys zs → Reordering xs zs

private theorem Reordering.preserves {xs ys : List α} (perm : Reordering xs ys) :
    (∀ x, x ∈ xs ↔ x ∈ ys) ∧
    ∀ p : α → Bool, (xs.filter p).length = (ys.filter p).length := by
  induction perm with
  | refl => exact ⟨fun _ => Iff.rfl,fun _ => rfl⟩
  | cons x _ ih =>
    refine ⟨fun y => by simp only [List.mem_cons,ih.1],?_⟩
    intro p
    cases h : p x <;> simp [List.filter,h,ih.2]
  | swap x y xs =>
    refine ⟨fun z => by simp [List.mem_cons,or_left_comm],?_⟩
    intro p
    cases hx : p x <;> cases hy : p y <;> simp [List.filter,hx,hy]
  | trans _ _ left right =>
    exact ⟨fun x => (left.1 x).trans (right.1 x),fun p => (left.2 p).trans (right.2 p)⟩

theorem reordered_claims (r : Roster K P A) (rows : List (Claim K P A))
    (perm : Reordering rows r.claims) (give : Right → K → Option A)
    (pay : K → Nat → B) (cut seen : Moment) :
    let s := {r with claims := rows}
    (∀ ref, (s.assess ref give cut seen).toOption = (r.assess ref give cut seen).toOption) ∧
    (∀ c, s.MayObtain c give cut seen ↔ r.MayObtain c give cut seen) ∧
    ∀ ref, s.money ref cut seen pay = r.money ref cut seen pay := by
  obtain ⟨same,counts⟩ := perm.preserves
  exact ⟨fun ref => r.assess_reorder rows ref give cut seen same counts,
    fun c => r.mayObtain_reorder rows c give cut seen same counts,
    fun ref => r.money_reorder rows ref cut seen pay same counts⟩

end Obligations.Audit.IndividualThingConsistency
