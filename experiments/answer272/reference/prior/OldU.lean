import Recipient
import Lean.Data.Json
open Lean Obligations.Audit Obligations.Audit.Trial272

structure TaskU where
  number : Nat
  cols : List Nat
  masks : List (List (List Nat))
  cases : List Outcomes
  deriving FromJson

def main : IO Unit := do
  let stream ← IO.getStdin
  repeat
    let line ← stream.getLine
    if line.isEmpty then break
    let .ok elem := Json.parse line | throw (IO.userError "Ошибка JSON")
    let .ok t := (fromJson? elem : Except String TaskU) | throw (IO.userError "Ошибка данных")
    let [[k],v]::_::_ := t.cases | throw (IO.userError "Нет получателя")
    if k != t.number then throw (IO.userError "Код получателя")
    let masks ← t.masks.mapM fun
      | [[j],vals,blocked] => pure (j,vals,blocked)
      | _ => throw (IO.userError "Условие чтения")
    let real := (B5.rawAndExamined ((k-1)::v)).2
    let result := Recipient.atKey k t.cols masks t.cases
    IO.println (toJson (elem,real,result)).compress
