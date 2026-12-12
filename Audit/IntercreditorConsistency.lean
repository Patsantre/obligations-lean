import Obligations.Intercreditor
import Obligations.Consistency

namespace Obligations.Audit.IntercreditorConsistency
open Intercreditor Consistency

/-- Один установленный платёж должника. Перечисления младшего кредитора
даны в порядке проводок. Срезы рассматриваются начиная с получения платежа. -/
structure History where
  opening : Claims
  receipt : Receipt opening
  received : Surety.Moment
  share : Nat
  fromPayment : share ≤ receipt.paid
  withinSenior : share ≤ opening.senior
  transfers : List (Surety.Moment × Nat)

def posted (h : History) (cut : Surety.Moment) : List Nat :=
  ((h.transfers.filter (fun row => !cut.before row.1)).map Prod.snd)

private def transferred : List Nat → Nat
  | [] => 0
  | x :: xs => x + transferred xs

private def forwardAll (p : Position) (xs : List Nat) (cap : transferred xs ≤ p.stillToForward) :
    Position :=
  match xs with
  | [] => p
  | x :: tail =>
    have bound : x + transferred tail ≤ p.stillToForward := cap
    forwardAll (p.forward x (by omega)) tail (by simp only [Position.forward]; omega)

private theorem forwardAll_balances (p : Position) (xs : List Nat) (cap : transferred xs ≤ p.stillToForward) :
    let q := forwardAll p xs cap
    q.claims.senior + transferred xs = p.claims.senior ∧
    q.claims.junior = p.claims.junior + transferred xs ∧
    q.stillToForward + transferred xs = p.stillToForward := by
  induction xs generalizing p with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons x tail ih =>
    have bound : x + transferred tail ≤ p.stillToForward := cap
    have le : x ≤ p.stillToForward := by omega
    let next := p.forward x le
    have rest : transferred tail ≤ next.stillToForward := by dsimp [next,Position.forward]; omega
    obtain ⟨s,j,r⟩ := ih next rest
    have covered := p.covered
    change (forwardAll next tail rest).claims.senior + (x + transferred tail) = _ ∧
      (forwardAll next tail rest).claims.junior = _ + (x + transferred tail) ∧
      (forwardAll next tail rest).stillToForward + (x + transferred tail) = _
    change _ = p.claims.senior - x at s
    change _ = p.claims.junior + x + transferred tail at j
    change _ = p.stillToForward - x at r
    exact ⟨by omega,by omega,by omega⟩

inductive Claim where
  | senior | junior | forward | total

def balance (p : Position) : Claim → Nat
  | .senior => p.claims.senior
  | .junior => p.claims.junior
  | .forward => p.stillToForward
  | .total => p.claims.total

def allocation : Model History Unit Unit Claim Nat Position where
  admissible a := a.knownThrough.before a.cut = false ∧ a.cut.before a.history.received = false ∧
    (∀ row ∈ a.history.transfers, row.1.before a.history.received = false) ∧
    transferred (posted a.history a.cut) ≤ a.history.share
  possible a p := p.claims.total + a.history.receipt.paid = a.history.opening.total ∧
    p.claims.senior + transferred (posted a.history a.cut) = a.history.opening.senior ∧
    p.stillToForward + transferred (posted a.history a.cut) = a.history.share
  derives a _ c n :=
    let h := a.history
    let sent := transferred (posted h a.cut)
    n = match c with
      | .senior => h.opening.senior - sent
      | .junior => h.opening.junior - h.receipt.paid + sent
      | .forward => h.share - sent
      | .total => h.opening.total - h.receipt.paid
  satisfies p c n := balance p c = n
  gap _ _ := False

theorem allocation_realizable : JointlyRealizable allocation := by
  intro a valid
  let h := a.history
  let xs := posted h a.cut
  let start := h.receipt.allocate h.share h.fromPayment h.withinSenior
  have cap : transferred xs ≤ start.stillToForward := valid.2.2.2
  let q := forwardAll start xs cap
  obtain ⟨s,j,r⟩ := forwardAll_balances start xs cap
  change q.claims.senior + transferred xs = h.opening.senior at s
  change q.claims.junior = h.opening.junior - h.receipt.paid + transferred xs at j
  change q.stillToForward + transferred xs = h.share at r
  have paid := h.receipt.withinClaim
  have total : q.claims.total + h.receipt.paid = h.opening.total := by
    unfold Claims.total
    omega
  refine ⟨q, ⟨total,s,r⟩, ?_⟩
  intro _ c n hn
  cases c <;> subst n
  · change q.claims.senior = h.opening.senior - transferred xs
    omega
  · exact j
  · change q.stillToForward = h.share - transferred xs
    omega
  · change q.claims.total = h.opening.total - h.receipt.paid
    omega

/-- Независимые условия сохранения сумм определяют каждый остаток однозначно. -/
theorem balances_unique (a : Assessment History Unit) (p q : Position)
    (hp : allocation.possible a p) (hq : allocation.possible a q) :
    ∀ c, balance p c = balance q c := by
  obtain ⟨tp,sp,rp⟩ := hp
  obtain ⟨tq,sq,rq⟩ := hq
  have total : p.claims.total = q.claims.total := by omega
  have senior : p.claims.senior = q.claims.senior := by omega
  have junior : p.claims.junior = q.claims.junior := by
    unfold Claims.total at total
    omega
  intro c
  cases c with
  | senior => exact senior
  | junior => exact junior
  | forward => change p.stillToForward = q.stillToForward; omega
  | total => exact total

theorem allocation_compatible : Compatible allocation :=
  joint_implies_compatible _ allocation_realizable

end Obligations.Audit.IntercreditorConsistency
