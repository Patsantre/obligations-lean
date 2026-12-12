import Obligations.Damages
import Obligations.PerformanceInKind

/-! Расчётная реконструкция для одного присуждения периодической судебной неустойки.
Назначение зачисления и валюта установлены. Суммы, поступившие сверх начисленного
на дату зачисления, требуют отдельного решения об их судьбе. -/
namespace Obligations.PerformanceInKind.CourtPayment
open Damages
open Surety (Moment)

inductive Issue (K : Type) where
  | file (why : Damages.Issue K)
  | exceedsAccrued (atTime : Moment)

structure Balance (P K : Type) where
  accrued : Nat
  credited : Nat
  unpaid : Nat
  duty : Option (Obligation P (K × Nat))

def paidThrough [DecidableEq K] (rows : List (Receipt K P)) (judgment : K) (cut : Moment) :=
  sumCredits (rows.filter (fun r => !cut.before r.when)) (.paidCourtAward judgment)

def supportedCredits [DecidableEq K] (record : CourtRecord c) (rows : List (Receipt K P))
    (judgment : K) (cut : Moment) : Bool :=
  (sumCredits rows (.paidCourtAward judgment) ≤ record.accrued cut.day) &&
    rows.all (fun r => r.credit != .paidCourtAward judgment ||
      paidThrough rows judgment r.when ≤ record.accrued r.when.day)

/-- Отрицательная проверка имеет числовое свидетельство на срезе либо
на момент одного из поступлений по тому же акту. -/
theorem excess_iff [DecidableEq K] (record : CourtRecord c) (rows : List (Receipt K P))
    (judgment : K) (cut : Moment) :
    supportedCredits record rows judgment cut = false ↔
      record.accrued cut.day < sumCredits rows (.paidCourtAward judgment) ∨
      ∃ r ∈ rows, r.credit = .paidCourtAward judgment ∧ record.accrued r.when.day <
        paidThrough rows judgment r.when := by
  simp [supportedCredits,List.all_eq_true,Bool.eq_false_iff,
    Classical.not_forall]
  by_cases cap : sumCredits rows (.paidCourtAward judgment) ≤ record.accrued cut.day <;>
    simp [cap, Nat.not_lt_of_ge, Nat.lt_of_not_ge, *]

/-- Для суммы одного назначения можно удалить любые проводки, если сохранены
все проводки этого назначения. Список уже проверен при чтении квитанций. -/
theorem sumCredits_filter [DecidableEq K] (rows : List (Receipt K P)) (kind : Credit K)
    (keep : Receipt K P → Bool) (relevant : ∀ r ∈ rows, r.credit = kind → keep r = true) :
    sumCredits (rows.filter keep) kind = sumCredits rows kind := by
  let step := fun (n : Nat) (r : Receipt K P) => if r.credit == kind then n+r.amount else n
  suffices ∀ n, (rows.filter keep).foldl step n = rows.foldl step n from this 0
  induction rows with
  | nil => intro n; rfl
  | cons r rs ih =>
    intro n
    have tail := ih (fun x mem => relevant x (List.Mem.tail _ mem))
    cases h : keep r with
    | true => simpa [List.filter,h,List.foldl] using tail (step n r)
    | false =>
      have other : r.credit ≠ kind := fun eq => Bool.noConfusion (h.symm.trans (relevant r (List.Mem.head _) eq))
      simpa [List.filter,h,List.foldl,step,other] using tail n

/-- Любые иные назначения можно исключить из проверенного журнала: проверка
допустимости платежей по этому акту на все даты поступлений даёт тот же ответ. -/
theorem supportedCredits_filter [DecidableEq K] (record : CourtRecord c) (rows : List (Receipt K P))
    (judgment : K) (cut : Moment) (keep : Receipt K P → Bool)
    (relevant : ∀ r ∈ rows, r.credit = .paidCourtAward judgment → keep r = true) :
    supportedCredits record (rows.filter keep) judgment cut = supportedCredits record rows judgment cut := by
  have total := sumCredits_filter rows _ keep relevant
  have dated (t : Moment) : paidThrough (rows.filter keep) judgment t = paidThrough rows judgment t := by
    let timely := fun r : Receipt K P => !t.before r.when
    have commute (xs : List (Receipt K P)) : (xs.filter keep).filter timely = (xs.filter timely).filter keep := by
      induction xs with
      | nil => rfl
      | cons x xs ih => cases h : keep x <;> cases ht : timely x <;> simp [List.filter,h,ht,ih]
    unfold paidThrough
    rw [commute rows]
    exact sumCredits_filter _ _ _ (fun r mem => relevant r (List.mem_filter.mp mem).1)
  have offenses :
      (∃ r ∈ rows.filter keep, r.credit = .paidCourtAward judgment ∧
        record.accrued r.when.day < paidThrough rows judgment r.when) ↔
      ∃ r ∈ rows, r.credit = .paidCourtAward judgment ∧
        record.accrued r.when.day < paidThrough rows judgment r.when := by
    constructor
    · rintro ⟨r,h,eq,excess⟩
      exact ⟨r,(List.mem_filter.mp h).1,eq,excess⟩
    · rintro ⟨r,h,eq,excess⟩
      exact ⟨r,List.mem_filter.mpr ⟨h,relevant r h eq⟩,eq,excess⟩
  have bad : supportedCredits record (rows.filter keep) judgment cut = false ↔
      supportedCredits record rows judgment cut = false := by simp only [excess_iff,total,dated,offenses]
  cases h : supportedCredits record (rows.filter keep) judgment cut <;>
    cases h' : supportedCredits record rows judgment cut <;> simp_all

def settle [DecidableEq K] [DecidableEq P] {c : Case P A} (record : CourtRecord c)
    (ref : Ref K P) (judgment currency : K) (file : File K P) (cut known : Moment) :
    Except (Issue K) (Balance P K) := do
  if ref != file.ref || currency != file.market.currency ||
      ref.debtor != c.obligation.duty.debtor || ref.creditor != c.obligation.duty.creditor then
    throw (.file .scope)
  if known.before cut || cut.day < c.asOf then throw (.file .chronology)
  if file.completeThrough.before cut then throw (.file .incomplete)
  let rows ← (file.entries cut known).mapError Issue.file
  let paid := sumCredits rows (.paidCourtAward judgment)
  if !supportedCredits record rows judgment cut then throw (.exceedsAccrued cut)
  let accrued := record.accrued cut.day
  return ⟨accrued,paid,accrued-paid,Money.paymentDuty ref.debtor ref.creditor (Prod.mk currency) (accrued-paid)⟩

end Obligations.PerformanceInKind.CourtPayment
