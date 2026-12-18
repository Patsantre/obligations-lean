import B5Projection
import Audit.Trial272.Maturity
import Audit.Trial272.Ending

/-!
В Б.5 отдельно выделены состояние расчёта и запрошенное значение.
Одинаковый код 0 может означать недоступную дату, отсутствие доказанной
просрочки или настоящую нулевую сумму. Для ответа нужна связь с полем.
-/
namespace B5.Readout
open Obligations Obligations.Audit Trial272 B5.Scope
set_option maxRecDepth 32768
set_option maxHeartbeats 20000000

/-- В эксперименте нет события оплаты, предшествующего дню 3,
и в день 3 по первому взносу уплачено только 6 из 10.
При состоявшейся доплате вектор показывает число последнего дня. -/
def lastDay : Vector → Option Nat
  | [received,first,last,_] => if 10 ≤ received && 0 < first then some last else none
  | _ => none

theorem question (received first last delay date : Nat) :
    lastDay [received,first,last,delay] = some date ↔
      10 ≤ received ∧ 0 < first ∧ last = date := by
  by_cases h : 10 ≤ received <;> by_cases g : 0 < first <;> simp [lastDay,h,g]

def terms (day amount cut : Nat) :=
  hearing Maturity.P032.docketKey [day,amount] cut 20 0

theorem notAssigned (day amount cut : Nat) (before : cut < day ∨ amount < 4) :
    (Maturity.P032.separate (terms day amount cut)).map lastDay = [none] := by
  by_cases h : cut < day
  · simp [Maturity.P032.separate, terms,hearing,h,one,lastDay]
  have l : 6 + amount < 10 := by omega
  simp [Maturity.P032.separate,terms,hearing,h,l,one,lastDay]

theorem paid (day cut : Nat) (after : day ≤ cut) :
    (Maturity.P032.separate (terms day 4 cut)).map lastDay =
      [some (if day = 5 then 12 else 15)] := by
  simp [Maturity.P032.separate,terms,hearing,Nat.not_lt.mpr after,one,lastDay]

theorem onlyPayment :
    Maturity.P032.actual (terms 6 3 16) = [[9,0,0,0]] ∧
    Maturity.P032.actual (terms 6 4 16) = [[10,7,15,1]] ∧
    Maturity.P032.actual (terms 7 4 16) = [[10,8,15,1]] :=
  ⟨rfl,rfl,rfl⟩

/-- По P149 вопрос о доказанности опоздания и вопрос об оценке
срока уведомления при доказанном знании банка имеют разные области. -/
def lateProved : Vector → Option Nat
  | [_,_,delay] => some delay
  | _ => none
def lateAfterKnowledge : Vector → Option Nat
  | [1,_,delay] => some delay
  | _ => none

theorem seen (received late : Nat) :
    lateAfterKnowledge [1,received,late] = lateProved [1,received,late] := rfl

def notice (sent evidence : Nat) :=
  Ending.P149.actual (hearing Ending.P149.docketKey [evidence,sent,1,1,2] 21 21 0)
theorem notTimely :
    notice 0 0 = [[0,0,0]] ∧ notice 1 0 = [[1,1,0]] ∧ notice 0 1 = [[1,0,1]] ∧
    (notice 0 0).map lateProved = (notice 1 0).map lateProved ∧
    (notice 0 0).map lateAfterKnowledge ≠ (notice 1 0).map lateAfterKnowledge :=
   ⟨rfl,rfl,rfl,rfl,by decide⟩

def indicate : Option Nat → Nat
  | none => 0
  | some u => u+1

def reports (p : Trial) (c k : Nat) (fs : Vector)
    (q z : Vector → Option Nat) : Outcomes :=
  let e := hearing p.key fs c k 0
  let a := p.applyRules e
  let b := p.independent e
  let values := fun query => (a ++ b).map (indicate ∘ query)
  [[a.length,b.length], values q,values z] ++ a ++ b

def probe : Vector → Outcomes
  | 32::c::k::fs => reports Maturity.P032.trial c k fs (fun r => r.get? 2) lastDay
  | 149::c::k::fs => reports Ending.P149.trial c k fs lateProved lateAfterKnowledge
  | _ => []

end B5.Readout
