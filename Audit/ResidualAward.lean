import Audit.AwardParagraphs
import Audit.CourtAwardParagraphs

namespace Obligations.Audit.ResidualAward
open Consistency Composition Damages CourtOffsetConsistency CourtCappedAward
open Repeated Repeated.AwardsLedger AwardCredits
open Surety (Moment)

variable {K P : Type} [DecidableEq K] [DecidableEq P]
variable (f : File K P) (cut known : Moment)

/-- Тот же предварительный запрос, что и в grossDamages.
Неизвестный ответ на него не мешает проверке нужной суммы. -/
def measure (x : Nat) : Except (Issue K) Nat :=
  if (f.boundedDamages 1 cut known).toOption == some 0 then .ok 0
  else f.boundedDamages x cut known

theorem shrink {x z : Nat} (checked : measure f cut known x = .ok z) (y : Nat) (le : y ≤ x) :
    measure f cut known y = .ok (min y z) := by
  unfold measure at checked ⊢
  split at checked
  · rename_i h
    cases checked
    simp [h]
  · rename_i h
    rw [if_neg h]
    exact DamageBoundRestriction.file f cut known le checked

theorem same {x z : Nat} (bound : f.boundedDamages x cut known = .ok z) :
    measure f cut known x = .ok z := by
  unfold measure
  split
  · rename_i zero
    have big : f.boundedDamages 1 cut known = .ok 0 := by
      cases eq : f.boundedDamages 1 cut known <;> simp [eq,Except.toOption] at zero
      exact congrArg Except.ok zero
    have self := DamageBoundRestriction.file f cut known (Nat.le_refl x) bound
    rw [bound] at self
    have cap := Except.ok.inj self
    by_cases small : x = 0
    · rw [show z = 0 by omega]
    · have h := DamageBoundRestriction.file f cut known (show 1 ≤ x by omega) bound
      rw [big] at h
      have := Except.ok.inj h
      rw [show z = 0 by omega]
  · exact bound

variable (g : Hearing K P) (l : Ledger g f) (n : Nat)

theorem gross_with (interest : Nat) (upTo : Option Nat) :
    PenaltyRecovery.grossDamages f (.ok true) .offset (.ok n) g.assessment.cut
      g.assessment.knownThrough (.ok interest) upTo =
    measure f g.assessment.cut g.assessment.knownThrough
      (upTo.elim (l.loss.net-interest-n) (min (l.loss.net-interest-n))) := by
  simp [PenaltyRecovery.grossDamages,measure,bind,Except.bind,pure,Except.pure,Except.map,
    Penalty.DamagesRule.split]
  split
  · rfl
  split
  · rename_i err eq
    have bad : Except.ok l.restored = Except.error err := l.rests.symm.trans eq
    contradiction
  · rename_i xs eq
    have rows : xs = l.restored := Except.ok.inj (eq.symm.trans l.rests)
    rw [rows,l.assessed]
    by_cases zero : l.loss.net = 0
    · simp [zero]
    · by_cases covers : l.loss.net ≤ interest
      · simp [zero,Nat.sub_eq_zero_of_le covers]
      · simp [zero,show 0 < l.loss.net-interest by omega]

theorem gross (upTo : Option Nat) :
    PenaltyRecovery.grossDamages f (.ok true) .offset (.ok n) g.assessment.cut
      g.assessment.knownThrough (.ok 0) upTo =
    measure f g.assessment.cut g.assessment.knownThrough
      (upTo.elim (l.loss.net-n) (min (l.loss.net-n))) := by
  exact gross_with f g l n 0 upTo

def due (n z : Nat) : PaymentAllocation.Amounts := ⟨n,z⟩

theorem settled {z : Nat}
    (checked : measure f g.assessment.cut g.assessment.knownThrough (l.loss.net-n) = .ok z) :
    balancesAt g.assessment f n =
      .ok ((summary (due n z) (sumCredits l.penalties .paidPenalty)
        (sumCredits l.damages .paidDamages)).due.first,
        (summary (due n z) (sumCredits l.penalties .paidPenalty)
        (sumCredits l.damages .paidDamages)).due.second) := by
  have total := gross f g l n none
  simp only [Option.elim,checked] at total
  have limited (paid : Nat) :
      PenaltyRecovery.grossDamages f (.ok true) .offset (.ok n) g.assessment.cut
        g.assessment.knownThrough (.ok 0) (some paid) = .ok (min z paid) := by
    rw [gross f g l n]
    simp only [Option.elim]
    have cap := shrink _ _ _ checked _ (Nat.le_refl _)
    rw [checked] at cap
    have bound := Except.ok.inj cap
    rw [shrink _ _ _ checked _ (Nat.min_le_left _ _)]
    congr 1
    omega
  let report := PenaltyRecovery.settleAmounts f (.ok true) .offset (.ok n) (.ok 0)
    g.assessment.cut g.assessment.knownThrough false
  let result := summary (due n z) (sumCredits l.penalties .paidPenalty) (sumCredits l.damages .paidDamages)
  have both : report.penalty = .ok result.due.first ∧ report.damages = .ok result.due.second := by
    simp [report,result,PenaltyRecovery.settleAmounts,Id.run,PenaltyRecovery.balance,total,limited,
      l.fines,l.payments,bind,Except.bind,pure,Except.pure,Penalty.DamagesRule.remaining,
      due,summary,show (Penalty.DamagesRule.offset == .chooseLoss) = false by decide]
    constructor <;> repeat' first | split | apply congrArg Except.ok | rfl | omega
  unfold balancesAt
  change (do return (← report.penalty,← report.damages)) = _
  rw [both.1,both.2]
  rfl

theorem necessary {b : Nat × Nat} (ok : balancesAt g.assessment f n = .ok b) :
    ∃ z, measure f g.assessment.cut g.assessment.knownThrough (l.loss.net-n) = .ok z := by
  cases e : measure f g.assessment.cut g.assessment.knownThrough (l.loss.net-n) with
  | ok z => exact ⟨z,rfl⟩
  | error err =>
    have total := gross f g l n none
    simp only [Option.elim,e] at total
    simp only [balancesAt,PenaltyRecovery.settleAmounts,Id.run,Bool.not_false,if_true,
      PenaltyRecovery.balance,total,bind,Except.bind] at ok
    split at ok <;> contradiction

variable (s : Snapshot K P) (rows : List (Receipt K P))

def state (n z : Nat) := run (due n z) rows

def report (n z : Nat) : Outcome :=
  let v := state rows n z
  .settled n v.due.first v.due.second

def numeric (n : Nat) := ∃ z, measure s.ledger.file s.cut s.known (s.ledger.loss.net-n) = .ok z ∧
  s.observed.holds (report rows n z)

def allowed (x : Option Nat) := s.range.admits x ∧ match x with
  | none => s.observed.gapAllowed
  | some v => numeric s rows v

private theorem pieces (q : Observation) (p d l m u x y z : Nat)
    (lm : l ≤ m) (mu : m ≤ u) (yx : y ≤ x) (zy : z ≤ y)
    (grow : l+x ≤ m+y) (grow' : m+y ≤ u+z)
    (side : u ≤ p ∨ p ≤ l)
    (left : q.holds (.settled l (l-p-(d-x)) (x-d-(p-l))))
    (right : q.holds (.settled u (u-p-(d-z)) (z-d-(p-u)))) :
    q.holds (.settled m (m-p-(d-y)) (y-d-(p-m))) := by
  simp only [Observation.holds] at left right ⊢
  obtain ⟨a,b,c⟩ := q.intervals
  have sum (v w : Nat) : v-p-(d-w)+(w-d-(p-v)) = v+w-(p+d) := by omega
  rw [sum] at left right ⊢
  refine ⟨a _ _ _ (by omega) (by omega) left.1 right.1,?_,
    c _ _ _ (by omega) (by omega) left.2.2 right.2.2⟩
  rcases side with low | high
  · exact b _ _ _ (by omega) (by omega) left.2.1 right.2.1
  · exact b _ _ _ (by omega) (by omega) right.2.1 left.2.1

theorem between (l m u : Nat) (lm : l ≤ m) (mu : m ≤ u)
    (side : u ≤ sumCredits rows .paidPenalty ∨ sumCredits rows .paidPenalty ≤ l)
    (left : allowed s rows (some l)) (right : allowed s rows (some u)) :
    allowed s rows (some m) := by
  obtain ⟨lo,x,bx,ox⟩ := left
  obtain ⟨hi,z,bz,oz⟩ := right
  have mid := shrink _ _ _ bx (s.ledger.loss.net-m) (by omega)
  have last := shrink _ _ _ bx (s.ledger.loss.net-u) (by omega)
  have self := shrink _ _ _ bx _ (Nat.le_refl _)
  rw [bz] at last
  rw [bx] at self
  have ex := Except.ok.inj self
  have ez := Except.ok.inj last
  refine ⟨?_,_,mid,?_⟩
  · exact Repeated.between s.range (l+1) (m+1) (u+1) (by omega) (by omega) lo hi
  · simp only [report,state,run_exact,summary,due] at ox oz ⊢
    exact pieces _ _ _ _ _ _ _ _ _ lm mu (by omega) (by omega) (by omega) (by omega) side ox oz

def band (low high : Nat) (v : Nat) := low ≤ v ∧ v ≤ high ∧ allowed s rows (some v)

theorem convex (low high : Nat)
    (side : high ≤ sumCredits rows .paidPenalty ∨ sumCredits rows .paidPenalty ≤ low) :
    NatInterval (band s rows low high) := by
  rintro l m u lm mu ⟨l₁,_,x⟩ ⟨_,u₂,y⟩
  exact ⟨by omega,by omega,between s rows l m u lm mu (by omega) x y⟩

end Obligations.Audit.ResidualAward
