import Audit.InterestPaymentHistory

namespace Obligations.Audit.InterestPaymentEvidence
open CourtInterestSettlement InterestPaymentHistory

def within (balance due : AmountsDue) : Prop :=
  balance.interest ≤ due.interest ∧ balance.penalty ≤ due.penalty ∧ balance.damages ≤ due.damages

/-- Когда известна только общая сумма и разрешено произвольное разбиение,
описание всех возможных остатков не требует перебора денежных единиц. -/
theorem divisible_exact (due remaining : AmountsDue) (paid : Nat) :
    (∃ shares, shares.total = paid ∧ allocate due shares = remaining) ↔
      within remaining due ∧ remaining.total = due.total-paid := by
  constructor
  · rintro ⟨shares,rfl,rfl⟩
    refine ⟨?_,conservation ..⟩
    simp only [within,allocate]
    exact ⟨Nat.le_trans (Nat.sub_le ..) (Nat.sub_le ..),
      Nat.le_trans (Nat.sub_le ..) (Nat.le_trans (Nat.sub_le ..) (Nat.sub_le ..)),
      Nat.le_trans (Nat.sub_le ..) (Nat.le_trans (Nat.sub_le ..) (Nat.sub_le ..))⟩
  · rintro ⟨⟨hi,hp,hd⟩,sum⟩
    simp only [AmountsDue.total] at sum
    by_cases over : due.total ≤ paid
    · change due.interest+due.penalty+due.damages ≤ paid at over
      refine ⟨⟨paid,0,0⟩,by simp [AmountsDue.total],?_⟩
      apply (AmountsDue.mk.injEq ..).mpr
      simp only [allocate]
      constructor <;> first | omega | constructor <;> omega
    · change ¬ due.interest+due.penalty+due.damages ≤ paid at over
      refine ⟨⟨due.interest-remaining.interest,due.penalty-remaining.penalty,due.damages-remaining.damages⟩,?_,?_⟩
      · simp only [AmountsDue.total]; omega
      · apply (AmountsDue.mk.injEq ..).mpr
        simp only [allocate]
        constructor <;> first | omega | constructor <;> omega

inductive Destination where
  | interest | penalty | damages
  deriving DecidableEq

def Destination.payment (dest : Destination) (amount : Nat) : AmountsDue :=
  match dest with
  | .interest => ⟨amount,0,0⟩
  | .penalty => ⟨0,amount,0⟩
  | .damages => ⟨0,0,amount⟩

/-- На входе каждая установленная квитанция одного эпизода встречается
один раз. Целый платёж можно отнести к одному из указанных назначений.
Ведомость проверяет накопленные платежи при начислениях своей даты. -/
inductive Event where
  | receipt (amount : Nat) (allowed : List Destination)
  | observation (due remaining : AmountsDue)

inductive Explains : List Event → AmountsDue → AmountsDue → Prop where
  | nil : Explains [] paid paid
  | receipt (member : dest ∈ allowed) (tail : Explains rest (add paid (dest.payment amount)) final) :
      Explains (.receipt amount allowed :: rest) paid final
  | observation (agrees : allocate due paid = remaining) (tail : Explains rest paid final) :
      Explains (.observation due remaining :: rest) paid final

private def insert (v : AmountsDue) (xs : List AmountsDue) : List AmountsDue :=
  if v ∈ xs then xs else v :: xs

private theorem insert_mem (x v : AmountsDue) (xs : List AmountsDue) :
    x ∈ insert v xs ↔ x = v ∨ x ∈ xs := by
  unfold insert
  split
  · rename_i mem
    constructor
    · exact Or.inr
    · rintro (rfl | h) <;> assumption
  · exact List.mem_cons

private def distinct (xs : List AmountsDue) := xs.foldr insert []

private theorem distinct_mem (x : AmountsDue) (xs : List AmountsDue) :
    x ∈ distinct xs ↔ x ∈ xs := by
  induction xs with
  | nil => rfl
  | cons v rest ih => exact (insert_mem x v _).trans ((or_congr_right ih).trans List.mem_cons.symm)

def run : List Event → List AmountsDue → List AmountsDue
  | [],xs => xs
  | .receipt amount allowed :: rest,xs =>
    run rest (distinct (xs.bind fun paid => allowed.map (fun d => add paid (d.payment amount))))
  | .observation due remaining :: rest,xs =>
    run rest (xs.filter fun paid => decide (allocate due paid = remaining))

theorem run_exact (events : List Event) (states : List AmountsDue) (final : AmountsDue) :
    final ∈ run events states ↔ ∃ paid ∈ states, Explains events paid final := by
  induction events generalizing states with
  | nil =>
    constructor
    · intro h; exact ⟨final,h,.nil⟩
    · rintro ⟨p,h,trace⟩; cases trace; exact h
  | cons event rest ih =>
    cases event with
    | receipt n allowed =>
      rw [run,ih]
      constructor
      · rintro ⟨next,found,tail⟩
        obtain ⟨paid,mem,step⟩ := (Consistency.Composition.member_bind ..).mp ((distinct_mem ..).mp found)
        obtain ⟨d,admitted,rfl⟩ := List.mem_map.mp step
        exact ⟨paid,mem,.receipt admitted tail⟩
      · rintro ⟨paid,mem,trace⟩
        cases trace with
        | receipt admitted tail =>
          exact ⟨_,(distinct_mem ..).mpr ((Consistency.Composition.member_bind ..).mpr
            ⟨paid,mem,List.mem_map_of_mem _ admitted⟩),tail⟩
    | observation due remaining =>
      rw [run,ih]
      constructor
      · rintro ⟨paid,found,tail⟩
        obtain ⟨mem,agrees⟩ := List.mem_filter.mp found
        exact ⟨paid,mem,.observation (of_decide_eq_true agrees) tail⟩
      · rintro ⟨paid,mem,trace⟩
        cases trace with
        | observation agrees tail => exact ⟨paid,List.mem_filter.mpr ⟨mem,decide_eq_true agrees⟩,tail⟩

open Damages

private def destination : Credit K → Option Destination
  | .paidInterest395 => some .interest
  | .paidPenalty => some .penalty
  | .paidDamages => some .damages
  | _ => none

def knownEvents : List (Receipt K P) → List Event
  | [] => []
  | row :: rest =>
    match destination row.credit with
    | none => knownEvents rest
    | some d => .receipt row.amount [d] :: knownEvents rest

def totals [DecidableEq K] (rows : List (Receipt K P)) : AmountsDue :=
  ⟨sumCredits rows .paidInterest395,sumCredits rows .paidPenalty,sumCredits rows .paidDamages⟩

private theorem fixed_step (d : Destination) (amount : Nat) (rest : List Event) (paid : AmountsDue) :
    run (.receipt amount [d] :: rest) [paid] = run rest [add paid (d.payment amount)] := rfl

theorem known_replay [DecidableEq K] [DecidableEq P] (rows : List (Receipt K P)) (paid : AmountsDue) (rest : List Event) :
    run (knownEvents rows ++ rest) [paid] = run rest [add paid (totals rows)] := by
  induction rows generalizing paid with
  | nil => cases paid; rfl
  | cons row rows ih =>
    cases credit : row.credit <;>
      simp only [knownEvents,credit,destination,List.cons_append,fixed_step,ih]
    all_goals apply congrArg (fun next => run rest [next])
    all_goals apply (AmountsDue.mk.injEq ..).mpr
    all_goals simp [add,Destination.payment,totals,DefaultInterestConsistency.credit_cons,credit,Nat.add_assoc]


private theorem filter_amount [DecidableEq K] [DecidableEq P] (rows : List (Receipt K P)) (kind : Credit K) :
    sumCredits (rows.filter (fun row => row.credit == kind)) kind = sumCredits rows kind := by
  induction rows with
  | nil => rfl
  | cons x xs ih =>
    cases hit : x.credit == kind <;> simp [List.filter,hit,ih,DefaultInterestConsistency.credit_cons]

variable {K P : Type} [DecidableEq K] [DecidableEq P]
variable {h : CourtOffsetConsistency.Hearing K P} {f : File K P} {a : DefaultInterest.Account K P}
  {p : DefaultInterest.Pricing K P} {r : DefaultInterest.Arrangement K P}

theorem checked_totals (l : InterestLedger h f a p r)
    (allRows : f.entries h.assessment.cut h.assessment.knownThrough = .ok rows) :
    totals rows = paidAt l := by
  have one (kind : Credit K) (items : List (Receipt K P))
      (checked : f.entries h.assessment.cut h.assessment.knownThrough (· == kind) = .ok items) :
      sumCredits rows kind = sumCredits items kind := by
    rw [ReceiptHistory.selected_from_all f _ _ _ allRows checked,filter_amount]
  exact (AmountsDue.mk.injEq ..).mpr ⟨one _ _ l.receipts,one _ _ l.fines,one _ _ l.payments⟩

/-- На полностью установленной выписке проверка по квитанциям принимает
ровно тот остаток, который возвращает расчёт по тому же делу. -/
theorem ledger_agreement (l : InterestLedger h f a p r) (n : Nat) (remaining : AmountsDue)
    (allRows : f.entries h.assessment.cut h.assessment.knownThrough = .ok rows) :
    paidAt l ∈ run (knownEvents rows ++ [.observation (dueAt l n) remaining]) [⟨0,0,0⟩] ↔
      jointBalances h f n a p r = .ok remaining := by
  rw [known_replay,checked_totals l allRows,ledger_exact l n]
  have zero : add ⟨0,0,0⟩ (paidAt l) = paidAt l := by simp [add,paidAt]
  rw [zero]
  change _ ↔ Except.ok (allocate (dueAt l n) (paidAt l)) = Except.ok remaining
  by_cases same : allocate (dueAt l n) (paidAt l) = remaining <;> simp [run,same]

/-- В двух ведомостях одного архива повторно предъявляются только
проверки остатков. Квитанции между срезами добавляются один раз. -/
theorem two_ledgers (first : ArchiveLedger early h f a p r) (last : ArchiveLedger late h f a p r)
    (order : late.cut.before early.cut = false) (n : Nat) (left right : AmountsDue)
    (one : f.entries early.cut early.known = .ok xs) (two : f.entries late.cut late.known = .ok ys) :
    let extra := ys.filter (fun row => early.cut.before row.when)
    let events := knownEvents xs ++ .observation (dueAt first n) left ::
      (knownEvents extra ++ [.observation (dueAt last n) right])
    paidAt last ∈ run events [⟨0,0,0⟩] ↔
      jointBalances ((early.fromFile f).view h) (early.fromFile f).file n a p r = .ok left ∧
      jointBalances ((late.fromFile f).view h) (late.fromFile f).file n a p r = .ok right := by
  let extra := ys.filter (fun row => early.cut.before row.when)
  have old := checked_totals first one
  have cumulative := checked_totals last two
  have split (kind : Credit K) : sumCredits ys kind = sumCredits xs kind + sumCredits extra kind := by
    rw [ReceiptHistory.earlier_entries f _ _ _ _ order one two]
    exact split_credit ys kind early.cut
  have money : add (paidAt first) (totals extra) = paidAt last := by
    rw [← old,← cumulative]
    exact (AmountsDue.mk.injEq ..).mpr ⟨(split _).symm,(split _).symm,(split _).symm⟩
  have zero : add ⟨0,0,0⟩ (totals xs) = paidAt first := by simp [← old,totals,add]
  dsimp only
  rw [known_replay,zero,ledger_exact first n,ledger_exact last n]
  change _ ↔ Except.ok (allocate (dueAt first n) (paidAt first)) = Except.ok left ∧
    Except.ok (allocate (dueAt last n) (paidAt last)) = Except.ok right
  by_cases firstOK : allocate (dueAt first n) (paidAt first) = left
  · simp only [run, List.filter,firstOK,decide_True,if_true]
    rw [known_replay,money]
    by_cases lastOK : allocate (dueAt last n) (paidAt last) = right <;> simp [run,lastOK]
  · have empty (steps : List Event) : run steps [] = [] := by
      induction steps with
      | nil => rfl
      | cons e es ih => cases e <;> exact ih
    simp [run,firstOK,empty]

private def receipt : Event := .receipt 2 [.interest,.damages]
private def early : Event := .observation ⟨2,1,2⟩ ⟨0,1,2⟩
private def late : Event := .observation ⟨3,1,2⟩ ⟨3,1,0⟩
private def unpaid : AmountsDue := ⟨0,0,0⟩

example : run [receipt,early] [unpaid] = [⟨2,0,0⟩] ∧
    run [receipt,late] [unpaid] = [⟨0,0,2⟩] ∧ run [receipt,early,late] [unpaid] = [] :=
  ⟨rfl,rfl,rfl⟩

example : (∃ shares, shares.total = 2 ∧ allocate ⟨2,1,2⟩ shares = ⟨1,1,1⟩) ∧
    run [receipt,.observation ⟨2,1,2⟩ ⟨1,1,1⟩] [unpaid] = [] :=
  ⟨⟨⟨1,0,1⟩,rfl,rfl⟩,rfl⟩

end Obligations.Audit.InterestPaymentEvidence
