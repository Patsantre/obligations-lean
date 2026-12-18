import Options272
import Lean.Data.Json
open Lean Ledger
structure LabeledRequest where
  form : Nat
  blocks : Ledger.Detail.Bundle
  deriving FromJson

def main : IO Unit := do
  let h ← IO.getStdin
  repeat
    let s ← h.getLine
    if s.isEmpty then break
    let .ok object := Json.parse s | throw (IO.userError "invalid JSON")
    let .ok r := (fromJson? object : Except String LabeledRequest) | throw (IO.userError "invalid fields")
    if r.form == 0 || r.form > 272 then throw (IO.userError "unknown form")
    let answer := Detail.assess (Ledger.select r.form) (Detail.vary r.form) r.blocks
    IO.println (toJson [object,toJson answer]).compress
