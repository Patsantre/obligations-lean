import JournalProfiles
import Lean.Data.Json
open Lean Ledger

/-- Запрос содержит только номер формы, факты и предложенные строки. -/
structure Request where
  form : Nat
  submission : Sheet
  deriving FromJson

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let .ok elem := Json.parse line | throw (IO.userError "bad JSON")
    let .ok t := (fromJson? elem : Except String Request) | throw (IO.userError "bad shape")
    if t.form == 0 || t.form > 272 then throw (IO.userError "unknown form")
    let result := Journal.attached (Ledger.select t.form) t.form t.submission
    IO.println (toJson [elem,toJson result]).compress
