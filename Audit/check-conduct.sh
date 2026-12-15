#!/usr/bin/env bash
# Each argument is one obligation, comma separates possible performances.
set -euo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Conduct.lean" <<'LEAN'
import Audit.BookJointChoiceCheck
open Obligations Obligations.Audit.BookJointChoice

def parseAct (s : String) : Option (Content String) := do
  let name := s.drop 1
  if name.trim.isEmpty || name.trim != name then return ← none
  if s.startsWith "+" then return .perform name
  if s.startsWith "-" then return .refrain name
  none

def main (args : List String) : IO Unit := do
  if args.isEmpty then throw (IO.userError "Укажите хотя бы одно требование")
  let some rows := args.mapM (fun s => (s.splitOn ",").mapM parseAct)
    | throw (IO.userError "Нужны непустые имена действий с + или - перед каждым именем")
  let fetch := fun n : Nat => (rows.get? n).getD []
  match diagnose fetch (List.range rows.length) with
  | .inl xs =>
    let yes := xs.filterMap fun c => match c with
      | .perform e => some e
      | .refrain _ => none
    IO.println ("Выполнимо. Совершить " ++ reprStr yes.eraseDups)
  | .inr js =>
    IO.println ("Конфликт требований " ++ reprStr (js.reverse.map (·+1)))
LEAN
LEAN_PATH=.lake/build/lib lean --run "$tmp/Conduct.lean" -- "$@"
