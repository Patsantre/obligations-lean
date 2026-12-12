import Audit.RepeatedSecurity
import Audit.CourtAwardHistory

namespace Obligations.Audit.Repeated.AwardsLedger
open Consistency Composition CourtAwardRange CourtOffsetConsistency

/-- Ограничения на два самостоятельных остатка и на их сумму.
Отсутствующее наблюдение задаётся предикатом True. -/
structure Observation where
  penalty : Nat → Prop
  damages : Nat → Prop
  total : Nat → Prop
  gapAllowed : Prop
  intervals : NatInterval penalty ∧ NatInterval damages ∧ NatInterval total

def Observation.holds (q : Observation) : Outcome → Prop
  | .openMinimum => q.gapAllowed
  | .settled _ p d => q.penalty p ∧ q.damages d ∧ q.total (p+d)

variable {K P I : Type} [DecidableEq K] [DecidableEq P]
structure Snapshot (K P : Type) where
  cut : Surety.Moment
  known : Surety.Moment
  ledger : OffsetDamagesConsistency.History K P
  observed : Observation
  range : Awards

variable (h : Hearing K P) (terms : TariffFile K P) (s : Snapshot K P)

def view : Hearing K P :=
  {h with assessment := {h.assessment with cut := s.cut,knownThrough := s.known}}

def Ready :=
  PenaltyConsistency.model.admissible ((view h s).tariffAssessment terms) ∧
  PenaltyConsistency.court.admissible (view h s).assessment ∧
  (OffsetDamagesConsistency.model K P).admissible (settlement (view h s).assessment s.ledger 0) ∧
  available (view h s) terms s.ledger.file = .ok s.range

def Explains (x : Option Nat) (o : Outcome) :=
  Witness PenaltyConsistency.model ((view h s).tariffAssessment terms)
    (some h.assessment.history.accrued) ∧
  fits (view h s).assessment s.ledger o ∧ o.award = x ∧
  (s.ledger.file.penalty.isSome → ∃ n, (view h s).readFiled s.ledger.file = .ok n ∧ x = some n) ∧
  s.observed.holds o

def reading (ledger : OffsetDamagesConsistency.History K P) : Option Nat → Outcome
  | none => .openMinimum
  | some n =>
    let p := Damages.sumCredits ledger.penalties .paidPenalty
    let d := Damages.sumCredits ledger.damages .paidDamages
    let extra := ledger.loss.net - n
    .settled n (n-p-(d-extra)) (extra-d-(p-n))

theorem computed (x : Option Nat) (o : Outcome) (w : fits (view h s).assessment s.ledger o)
    (choice : o.award = x) : o = reading s.ledger x := by
  subst x
  cases o with
  | openMinimum => rfl
  | settled n p d =>
    have e := w.2.1.1
    exact congrArg (fun z : Nat × Nat => Outcome.settled n z.1 z.2) e

def allowed (x : Option Nat) := s.range.admits x ∧ s.observed.holds (reading s.ledger x)

theorem exact (ready : Ready h terms s) (x : Option Nat) :
    allowed s x ↔ ∃ o, Explains h terms s x o := by
  obtain ⟨inc,valid,records,run⟩ := ready
  have eq := available_exact (view h s) terms s.ledger inc valid records run x
  constructor
  · rintro ⟨mem,obs⟩
    obtain ⟨tariff,o,w,c,f⟩ := eq.mp mem
    exact ⟨o,tariff,w,c,f,(computed h s x o w c).symm ▸ obs⟩
  · rintro ⟨o,tariff,w,c,f,obs⟩
    exact ⟨eq.mpr ⟨tariff,o,w,c,f⟩,(computed h s x o w c) ▸ obs⟩

private theorem numeric (l m u : Nat) (lm : l ≤ m) (mu : m ≤ u)
    (left : s.observed.holds (reading s.ledger (some l)))
    (right : s.observed.holds (reading s.ledger (some u))) :
    s.observed.holds (reading s.ledger (some m)) := by
  simp only [reading,Observation.holds] at left right ⊢
  obtain ⟨p,d,t⟩ := s.observed.intervals
  have sum (n a b loss : Nat) :
      n-a-(b-(loss-n)) + (loss-n-b-(a-n)) = max n loss - (a+b) := by omega
  rw [sum] at left right ⊢
  exact ⟨p _ _ _ (by omega) (by omega) left.1 right.1,
    d _ _ _ (by omega) (by omega) right.2.1 left.2.1,
    t _ _ _ (by omega) (by omega) left.2.2 right.2.2⟩

theorem interval : NatInterval (fun n => allowed s (decode n)) := by
  intro l m u lm mu left right
  refine ⟨between _ l m u lm mu left.1 right.1,?_⟩
  obtain ⟨hl,ol⟩ := left
  obtain ⟨hu,ou⟩ := right
  cases l with
  | zero =>
    cases m with
    | zero => exact ol
    | succ m =>
      cases u with
      | zero => omega
      | succ u => cases e : s.range <;> simp [e,decode,Awards.admits] at hl hu
  | succ l =>
    cases m with
    | zero => omega
    | succ m =>
      cases u with
      | zero => omega
      | succ u => exact numeric s l m u (by omega) (by omega) ol ou

theorem shared (snap : I → Snapshot K P) (i₀ : I) (ready : ∀ i, Ready h terms (snap i)) :
    (∃ x, ∀ i, Explains h terms (snap i) x (reading (snap i).ledger x)) ↔
      Pairwise (fun i => allowed (snap i)) := by
  constructor
  · rintro ⟨x,all⟩ i j
    exact ⟨x,(exact h terms _ (ready i) _).mpr ⟨_,all i⟩,
      (exact h terms _ (ready j) _).mpr ⟨_,all j⟩⟩
  intro pairs
  let p := fun i n => allowed (snap i) (decode n)
  have both : Pairwise p := by
    intro i j
    obtain ⟨x,l,r⟩ := pairs i j
    cases x with
    | none => exact ⟨0,l,r⟩
    | some n => exact ⟨n+1,l,r⟩
  have limit (v) (pass : p i₀ v) : v ≤ h.assessment.history.accrued.amount + 1 := by
    obtain ⟨o,_,w,c,_⟩ := (exact h terms _ (ready i₀) _).mp pass
    have court := w.1
    rw [c] at court
    cases v with
    | zero => exact Nat.zero_le _
    | succ n => exact Nat.succ_le_succ court.1.2.2.1
  have convex := fun i => interval (snap i)
  obtain ⟨n,_,all⟩ := shared_nat_of_pairs p _ convex (clip p i₀ _ limit convex both)
  refine ⟨decode n,fun i => ?_⟩
  obtain ⟨o,w⟩ := (exact h terms _ (ready i) _).mp (all i)
  rw [← computed h _ _ _ w.2.1 w.2.2.1]
  exact w

namespace Example
open CourtAwardHistory.Examples

private def record (p d : Nat) : Observation :=
  ⟨fun x => x = p,fun x => x = d,fun x => x = p+d,False,by
    unfold NatInterval
    exact ⟨by intros; omega,by intros; omega,by intros; omega⟩⟩

private def early (n : Nat) : Snapshot String String :=
  ⟨⟨2,0⟩,⟨2,0⟩,beforeDecision.ledger,record n (20-n),.interval 12 39⟩

private def late : Snapshot String String :=
  ⟨⟨4,0⟩,⟨4,0⟩,(afterDecision 16 16).ledger,record 16 0,.interval 16 16⟩

theorem checked (n) : Ready hearing CourtAwardHistory.Examples.terms (early n) ∧ Ready hearing CourtAwardHistory.Examples.terms late := by
  constructor <;> refine ⟨⟨rfl,⟨100,rfl⟩,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,?_⟩
  · change available hearing CourtAwardHistory.Examples.terms beforeDecision.ledger.file = .ok (.interval 12 39)
    rfl
  · change available ((afterDecision 16 16).hearing hearing) CourtAwardHistory.Examples.terms (afterDecision 16 16).ledger.file = .ok (.interval 16 16)
    rfl

theorem accepted :
    Explains hearing CourtAwardHistory.Examples.terms (early 16) (some 16) (.settled 16 16 4) ∧
    Explains hearing CourtAwardHistory.Examples.terms late (some 16) (.settled 16 16 0) := by
  have first := (exact hearing CourtAwardHistory.Examples.terms (early 16) (checked 16).1 (some 16)).mp
    ⟨⟨by decide,by decide⟩,rfl,rfl,rfl⟩
  have last := (exact hearing CourtAwardHistory.Examples.terms late (checked 16).2 (some 16)).mp
    ⟨⟨by decide,by decide⟩,rfl,rfl,rfl⟩
  obtain ⟨o,l⟩ := first
  obtain ⟨v,r⟩ := last
  rw [computed hearing _ _ _ l.2.1 l.2.2.1] at l
  rw [computed hearing _ _ _ r.2.1 r.2.2.1] at r
  exact ⟨l,r⟩

theorem split_conflict : allowed (early 15) (some 15) ∧ allowed late (some 16) ∧
    ¬ ∃ x, allowed (early 15) x ∧ allowed late x := by
  refine ⟨⟨⟨by decide,by decide⟩,rfl,rfl,rfl⟩,⟨⟨by decide,by decide⟩,rfl,rfl,rfl⟩,?_⟩
  rintro ⟨_ | n,l,r⟩
  · exact r.1
  · have limits : 16 ≤ n ∧ n ≤ 16 := r.1
    have e : n = 16 := by omega
    subst n
    exact (by decide : (16 : Nat) ≠ 15) l.2.1

end Example
end Obligations.Audit.Repeated.AwardsLedger
