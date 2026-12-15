#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
"${LAKE:-lake}" env lean --stdin <<'LEAN'
import Lean.Elab.Command
import Audit.BookOrderRegressions
open Obligations.Audit.BookFill.Sales.Timed.OrderAudit

def sample (x y m n : Nat) : Bool → Observation Nat
  | false => ⟨[⟨0,⟨2,0⟩,1⟩,⟨1,⟨3,0⟩,x⟩,⟨2,⟨3,0⟩,y⟩,⟨4,⟨4,0⟩,9⟩],⟨3,0⟩,fun l => l.id,m⟩
  | true => ⟨[⟨2,⟨3,0⟩,y⟩,⟨3,⟨3,0⟩,2⟩],⟨3,0⟩,fun l => l.id,n⟩

def brute (x y m n : Nat) (b : Bool) :=
  [0,1].any fun i => [0,1].any fun j =>
    1 + x*i + (if b then y else 0) == m && (if b then y else 0) + 2*j == n

run_cmd do
  let mut count := 0
  let mut viable := 0
  let mut ambiguous := 0
  for x in List.range 5 do
    for y in List.range 5 do
      for m in List.range 11 do
        for n in List.range 8 do
          let obs := sample x y m n
          let l := brute x y m n true
          let r := brute x y m n false
          let want := if l then (if r then Status.both else .before)
                      else (if r then Status.after else .conflict)
          unless status obs [false,true] 2 == want && status obs [true,false,true] 2 == want do
            throwError "Расхождение при {x}, {y}, {m}, {n}"
          count := count + 1
          if l || r then viable := viable + 1
          if l && r then ambiguous := ambiguous + 1
  Lean.logInfo m!"Семейств {count}, совместимы {viable}, оба порядка {ambiguous}"
LEAN
