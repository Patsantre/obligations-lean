import Obligations.Surety

/-! Пункт 2 ст. 364 и ст. 410. Для казуса с поручителем: одно доставленное
заявление кредитора, два рублёвых долга по основной сумме. Значение
на более раннюю дату отделено от сведений, доступных к этой дате. -/
namespace Obligations.Surety
open Security
variable {Id Party : Type}

inductive OffsetIssue where
  | cannotSetOff | interveningPerformance

structure OffsetNotice (Id Party : Type) where
  active : Installments Id Party
  passive : Counterclaim Id Party
  opening : List (Receipt Id)
  declarant : Party
  requested : Nat
  /-- Дата, на которую установлено наличие всех условий зачёта двух требований. -/
  effectiveOn : Nat
  deliveredOn : Option Nat

/-- Состояние по одной декларации. opening не содержит саму декларацию.
Если до её доставки по одному из долгов были новые платежи, для оценки
конкурирующих погашений нужен отдельный разбор. -/
def OffsetNotice.journalAt [DecidableEq Id] [DecidableEq Party] (n : OffsetNotice Id Party)
    (asOf : Nat) : Except OffsetIssue (List (Receipt Id)) := do
  let some notice := n.deliveredOn | return n.opening
  if asOf < notice then return n.opening
  let a := n.active
  if n.declarant != a.creditor || n.effectiveOn > notice then throw .cannotSetOff
  let between := fun d => decide (n.effectiveOn < d ∧ d ≤ notice)
  if a.payments.any (fun p => between p.day) ||
      n.opening.any (fun r => (r.debt = a.id || r.debt = n.passive.id) && between r.day) then
    throw .interveningPerformance
  let amountDue := ((postedInstallments a n.opening).position n.effectiveOn).due
  let counterPaid := received n.opening n.effectiveOn (fun r => r.debt = n.passive.id && r.part = .principal)
  let available := n.passive.available a.id a.debtor a.creditor n.effectiveOn - counterPaid
  let applied := min n.requested (min amountDue available)
  if applied = 0 then throw .cannotSetOff
  return n.opening ++ [⟨a.id,n.effectiveOn,.principal,applied,none⟩,
    ⟨n.passive.id,n.effectiveOn,.principal,applied,none⟩]

end Obligations.Surety
