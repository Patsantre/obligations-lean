#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
"${LAKE:-lake}" env lean --stdin <<'LEAN'
import Lean.Elab.Command
import Audit.BookOrderCycle
open Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Timeline

def ranks := (List.range 4).bind fun i => (List.range 4).bind fun j =>
  (List.range 4).bind fun a => (List.range 4).filterMap fun b =>
    if i != j && i != a && i != b && j != a && j != b && a != b then
      some (i,j,a,b)
    else none

def brute (x y m n : Nat) := ranks.any fun (i,j,a,b) =>
  (if i < a then x else 0) + (if j < a then y else 0) == m &&
  (if i < b then x else 0) + (if j < b then y else 0) == n

run_cmd do
  unless ranks.length == 24 do throwError "Неполный перебор"
  let mut count := 0
  let mut viable := 0
  let mut cycles := 0
  for x in List.range 5 do
    for y in List.range 5 do
      for m in List.range 10 do
        for n in List.range 10 do
          let obs := pair x y m n
          let want := brute x y m n
          unless feasible obs [false,true] == want && feasible obs [true,false,true] == want do
            throwError "Расхождение при {x}, {y}, {m}, {n}"
          count := count + 1
          if want then viable := viable + 1
          if !want && passes obs [false,true] then cycles := cycles + 1
  Lean.logInfo m!"Проверено {count}, совместимы {viable}, циклы {cycles}"
LEAN
