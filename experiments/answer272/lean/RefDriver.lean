import Catalog
import Completion
import Lean.Data.Json
open Lean Ledger

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let .ok elem := Json.parse line | throw (IO.userError "bad JSON")
    let .ok t := (fromJson? elem : Except String Sheet) | throw (IO.userError "bad shape")
    let [n]::a := t | throw (IO.userError "which form?")
    if n == 0 || n > 272 then throw (IO.userError "unknown form")
    let result := Narrow.recover (Ledger.select n) a
    IO.println (toJson [elem,toJson result]).compress
