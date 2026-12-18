import Compare
import Lean.Data.Json
open Whole Lean

structure Request where
  form : String
  original : Bool
  submission : Sheet
  deriving FromJson

def main : IO Unit := do
  let stream ← IO.getStdin
  repeat
    let line ← stream.getLine
    if line.isEmpty then break
    let .ok elem := Json.parse line | throw (IO.userError "Invalid JSON")
    let .ok t := (fromJson? elem : Except String Request) | throw (IO.userError "Invalid request")
    let f ← match t.form with
      | "interest" => pure Form.interest
      | "transfer" => pure Form.transfer
      | "examination" => pure Form.examination
      | "suspension" => pure Form.suspension
      | "deposit" => pure Form.deposit
      | _ => throw (IO.userError "Unknown form")
    let test := Experiment.now f t.original t.submission
    let prev := Experiment.previous f t.submission
    IO.println (toJson [elem,toJson test,toJson prev]).compress
