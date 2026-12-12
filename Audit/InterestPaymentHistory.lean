import Audit.CourtInterestSettlement
import Audit.ReceiptHistory

namespace Obligations.Audit.InterestPaymentHistory
open CourtInterestSettlement

def add (a b : AmountsDue) : AmountsDue :=
  ⟨a.interest+b.interest,a.penalty+b.penalty,a.damages+b.damages⟩

private def others (a : AmountsDue) := a.penalty+a.damages

private theorem interest_left (a p : AmountsDue) :
    (allocate a p).interest = min (a.interest-p.interest) (a.total-p.total) := by
  simp only [allocate,AmountsDue.total]
  omega

private theorem others_left (a p : AmountsDue) :
    others (allocate a p) = min (others a-others p) (a.total-p.total) := by
  have total := conservation a p
  have interest := interest_left a p
  change (allocate a p).interest + (allocate a p).penalty + (allocate a p).damages = _ at total
  dsimp only [others,AmountsDue.total] at *
  omega

private theorem penalty_left (a p : AmountsDue) :
    (allocate a p).penalty = min (a.penalty-p.penalty) (others (allocate a p)) := by
  let f := a.penalty-p.penalty-(p.damages-a.damages)
  let d := a.damages-p.damages-(p.penalty-a.penalty)
  let e := p.interest-a.interest
  change f-(e-d) = min (a.penalty-p.penalty) (f-(e-d)+(d-e))
  have bound : f ≤ a.penalty-p.penalty := Nat.sub_le ..
  by_cases covers : a.damages ≤ p.damages
  · have zero : d = 0 := by dsimp [d]; omega
    omega
  · have same : f = a.penalty-p.penalty := by dsimp [f]; omega
    omega

private theorem add_total (a b : AmountsDue) : (add a b).total = a.total+b.total := by
  simp only [add,AmountsDue.total]; omega

private theorem add_others (a b : AmountsDue) : others (add a b) = others a+others b := by
  simp only [add,others]; omega

private theorem min_sub (a b c : Nat) : min a b - c = min (a-c) (b-c) := by omega

/-- При неизменных начислениях остаток после платежей по всем трём
назначениям допускает последовательную обработку ведомостей. -/
theorem compose (due a b : AmountsDue) :
    allocate (allocate due a) b = allocate due (add a b) := by
  let old := allocate due a
  let step := allocate old b
  let batch := allocate due (add a b)
  have iBound : b.interest ≤ b.total := by simp [AmountsDue.total]; omega
  have oBound : others b ≤ b.total := by simp [others,AmountsDue.total]; omega
  have pBound : b.penalty ≤ others b := Nat.le_add_right ..
  have interest : step.interest = batch.interest := by
    simp only [step,old,batch,interest_left,conservation,add_total,min_sub]
    change min (min _ _) _ = min (due.interest-(a.interest+b.interest)) _
    omega
  have other : others step = others batch := by
    simp only [step,old,batch,others_left,conservation,add_total,add_others,min_sub]
    omega
  have shrink : others step ≤ others old - b.penalty := by
    have eq := others_left old b
    change others step = _ at eq
    omega
  have penalty : step.penalty = batch.penalty := by
    rw [show step.penalty = _ from penalty_left old b,show batch.penalty = _ from penalty_left due (add a b)]
    change min (old.penalty-b.penalty) (others step) = min (due.penalty-(a.penalty+b.penalty)) (others batch)
    rw [show old.penalty = _ from penalty_left due a,min_sub,← other]
    dsimp only [old] at shrink
    omega
  have damages : step.damages = batch.damages := by
    change step.penalty+step.damages = batch.penalty+batch.damages at other
    omega
  exact AmountsDue.mk.injEq .. |>.mpr ⟨interest,penalty,damages⟩

private theorem allocate_zero (due : AmountsDue) : allocate due ⟨0,0,0⟩ = due := by
  cases due
  simp [allocate]

def payments : List AmountsDue → AmountsDue
  | [] => ⟨0,0,0⟩
  | a :: rest => add a (payments rest)

theorem replay (due : AmountsDue) (batches : List AmountsDue) :
    batches.foldl allocate due = allocate due (payments batches) := by
  induction batches generalizing due with
  | nil => exact (allocate_zero due).symm
  | cons a rest ih => exact (ih (allocate due a)).trans (compose due a _)

open Damages CourtOffsetConsistency CourtAwardParagraphs
variable {K P : Type} [DecidableEq K] [DecidableEq P]

theorem split_credit (rows : List (Receipt K P)) (kind : Credit K) (early : Surety.Moment) :
    sumCredits rows kind =
      sumCredits (rows.filter (fun r => !early.before r.when)) kind +
      sumCredits (rows.filter (fun r => early.before r.when)) kind := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    cases date : early.before row.when <;>
      simp only [List.filter,date,Bool.not_true,Bool.not_false,Bool.false_eq_true,if_false,if_true,
        DefaultInterestConsistency.credit_cons,ih] <;> omega

variable {h : Hearing K P} {file : File K P} {a : DefaultInterest.Account K P}
  {p : DefaultInterest.Pricing K P} {r : DefaultInterest.Arrangement K P}

abbrev ArchiveLedger (s : Observation) (h : Hearing K P) (file : File K P)
    (a : DefaultInterest.Account K P) (p : DefaultInterest.Pricing K P) (r : DefaultInterest.Arrangement K P) :=
  InterestLedger ((s.fromFile file).view h) (s.fromFile file).file a p r

def dueAt (l : InterestLedger h file a p r) (n : Nat) : AmountsDue :=
  ⟨l.price.awarded,n,min (l.loss.net-l.price.awarded-n) l.cap⟩

def paidAt (l : InterestLedger h file a p r) : AmountsDue :=
  ⟨sumCredits l.rows .paidInterest395,sumCredits l.penalties .paidPenalty,sumCredits l.damages .paidDamages⟩

def paidAfter (early : Surety.Moment) (l : InterestLedger h file a p r) : AmountsDue :=
  let later := fun (row : Receipt K P) => early.before row.when
  ⟨sumCredits (l.rows.filter later) .paidInterest395,sumCredits (l.penalties.filter later) .paidPenalty,
    sumCredits (l.damages.filter later) .paidDamages⟩

theorem dated_payments (first : ArchiveLedger early h file a p r) (last : ArchiveLedger late h file a p r)
    (order : late.cut.before early.cut = false) :
    paidAt last = add (paidAt first) (paidAfter early.cut last) := by
  have split (kind : Credit K) (xs ys : List (Receipt K P))
      (one : file.entries early.cut early.known (· == kind) = .ok xs)
      (two : file.entries late.cut late.known (· == kind) = .ok ys) :
      sumCredits ys kind = sumCredits xs kind + sumCredits (ys.filter (fun row => early.cut.before row.when)) kind := by
    rw [ReceiptHistory.earlier_selected file _ _ _ _ order _ one two]
    exact split_credit ys kind early.cut
  exact (AmountsDue.mk.injEq ..).mpr ⟨split _ _ _ first.receipts last.receipts,
    split _ _ _ first.fines last.fines,split _ _ _ first.payments last.payments⟩

/-- При изменении начислений ранние платежи сначала учитываются в
обязательствах на позднюю дату. Затем зачитываются новые квитанции. -/
theorem later_balance (first : ArchiveLedger early h file a p r) (last : ArchiveLedger late h file a p r)
    (order : late.cut.before early.cut = false) (n : Nat) :
    jointBalances ((late.fromFile file).view h) (late.fromFile file).file n a p r =
      .ok (allocate (allocate (dueAt last n) (paidAt first)) (paidAfter early.cut last)) := by
  rw [ledger_exact last n,compose]
  change Except.ok (allocate _ (paidAt last)) = _
  rw [dated_payments first last order]
  rfl

theorem carry_balance (first : ArchiveLedger early h file a p r) (last : ArchiveLedger late h file a p r)
    (order : late.cut.before early.cut = false) (n : Nat) (unchanged : dueAt first n = dueAt last n) :
    (jointBalances ((early.fromFile file).view h) (early.fromFile file).file n a p r).map
      (fun balance => allocate balance (paidAfter early.cut last)) =
    jointBalances ((late.fromFile file).view h) (late.fromFile file).file n a p r := by
  rw [ledger_exact first n,later_balance first last order,← unchanged]
  rfl

/-- Рост начислений может изменить, к какому требованию относится уже
учтённый избыток платежа. Общая сумма в примере одинакова при обоих расчётах. -/
example : allocate ⟨1,3,2⟩ ⟨3,0,0⟩ = ⟨0,3,0⟩ ∧
    allocate ⟨3,3,2⟩ ⟨3,0,0⟩ = ⟨0,3,2⟩ ∧
    add (allocate ⟨1,3,2⟩ ⟨3,0,0⟩) ⟨2,0,0⟩ = ⟨2,3,0⟩ := ⟨rfl,rfl,rfl⟩

end Obligations.Audit.InterestPaymentHistory
