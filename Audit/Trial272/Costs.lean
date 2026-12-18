import Audit.Trial272.Kernel
import Audit.BookCostRegisterCore
import Audit.BookTermsExpenses

namespace Obligations.Audit.Trial272.Costs
open Surety (Moment)
open Obligations.Audit.Trial272
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false

open PerformanceCosts BookTerms BookCostRegister

def information (law clause : Bool) : BookTerms.Evidence Unit := fun _ s =>
  match s with
  | .statute => if law then some .debtor else none
  | .contract => if clause then some .creditor else none
  | _ => none

def retained (rule contract binding : Bool) :=
  information (rule && (binding || !contract)) (contract && !(rule && binding))

def allocation (rule contract binding : Bool) (fee : Nat) : Record :=
  let s : Sale Nat Nat := ⟨10,20,7,50⟩
  let raw := information rule contract
  let applicable := retained rule contract binding
  let role := chosen applicable ()
  let basis := if has applicable () .creditor then Basis.assigned .contract role
    else if has applicable () .debtor then Basis.assigned .statute role else Basis.generalRule
  let payer := bearsExpense s.delivery .performing basis
  [bit (clean raw [()]),bit (clean applicable [()]),payer,
    if payer == s.seller then fee else 0,if payer == s.buyer then fee else 0]

namespace P019
/- 2.3/§ · 42:40 · Obligations.Audit.BookTerms.assignment_exact
Поставка A7. Один расход на перевозку, продавец 10, покупатель 20 · Кто несёт расходы перевозки по накладной №7
Сарбаш, с. 42–43. При отсутствии иного основания расход на исполнение несёт должник. Старшинство при конкуренции ниже реконструировано.
Доставка включена в обязанность продавца. Закон назначает плательщиком продавца, оговорка покупателя. Сила закона 1 обязательная, 0 допускает отступление, 2 не выяснена. В последних двух случаях действительность оговорки проверена отдельно.
Поля фактов · law:указание закона;clause:оговорка;force:сила нормы;fee:тариф
Поля ведомости · raw:исходные назначения совместимы;cleaned:после выбора;who:плательщик;sellerCost:на продавце;buyerCost:на покупателе
При жёсткой норме расход 12 относится на продавца, при допустимом отступлении на покупателя. Отсутствие обоих указаний даёт общее правило.
У Сарбаша здесь нет полной шкалы источников. При неизвестной силе нормы сохранены обе ведомости. Позднейшие правила о дополнительных расходах на принятие сюда не входят. -/
def docketKey : String := "Поставка A7. Один расход на перевозку, продавец 10, покупатель 20 · Кто несёт расходы перевозки по накладной №7"

def inputs : List Input :=
  [hearing docketKey [1,1,1,12] 20 20 0,
   hearing docketKey [1,1,0,12] 20 20 0,
   hearing docketKey [1,1,2,12] 20 20 0,
   hearing docketKey [0,1,1,12] 20 20 0,
   hearing docketKey [1,0,1,12] 20 20 0,
   hearing docketKey [0,0,1,12] 20 20 0,
   hearing docketKey [1,1,1,19] 20 20 0,
   hearing docketKey [1,1,0,0] 20 20 0]

def actual (ev : Input) : Outcomes :=
  let law := ev.history.2.getD 0 0
  let clause := ev.history.2.getD 1 0
  let force := ev.history.2.getD 2 0
  let fee := ev.history.2.getD 3 0
  let bill := fun b => allocation (on law) (on clause) b fee
  if force == 2 then [bill true,bill false] else one (bill (on force))

def separate (ev : Input) : Outcomes :=
  let law := ev.history.2.getD 0 0
  let clause := ev.history.2.getD 1 0
  let force := ev.history.2.getD 2 0
  let fee := ev.history.2.getD 3 0
  let flag := bit (law + clause < 2)
  let debit := [flag,1,10,fee,0]
  let credit := [flag,1,20,0,fee]
  if clause == 0 then one debit
  else if law == 0 || force == 0 then one credit
  else if force == 2 then [debit,credit] else one debit

def balance (ev : Input) (sheet : Record) : Bool :=
  let law := ev.history.2.getD 0 0
  let clause := ev.history.2.getD 1 0
  let fee := ev.history.2.getD 3 0
  match sheet with
  | [raw,cleaned,who,sellerCost,buyerCost] =>
    cleaned == 1 && sellerCost + buyerCost == fee &&
      ((who == 10 && buyerCost == 0) || (who == 20 && sellerCost == 0)) &&
      (raw == 0) == (law == 1 && clause == 1)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,5,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[0,1,10,12,0]],[[0,1,20,0,12]],[[0,1,10,12,0],[0,1,20,0,12]],[[1,1,20,0,12]],[[1,1,10,12,0]],[[1,1,10,12,0]],[[0,1,10,19,0]],[[0,1,20,0,0]]] := by
  rw [trial.replay checked]
  rfl

theorem raw_conflict_iff (law clause : Bool) :
    (∃ out, consistent (information law clause) out) ↔ law = false ∨ clause = false := by
  rw [assignment_exact, ← cleanExact _ [()] (by intro i; cases i; simp)]
  cases law <;> cases clause <;> decide

theorem after_choice (law clause binding : Bool) :
    ∃ out, consistent (retained law clause binding) out ∧
      (∀ other, consistent (retained law clause binding) other → other = out) := by
  have ok : clean (retained law clause binding) [()] = true := by
    cases law <;> cases clause <;> cases binding <;> rfl
  have ok' := (cleanExact _ [()] (by intro i; cases i; simp)).mp ok
  obtain ⟨o,h⟩ := (assignment_exact _).mpr ok'
  exact ⟨o,h,fun x hx => BookTerms.unique _ x o hx h⟩
end P019

end Obligations.Audit.Trial272.Costs
