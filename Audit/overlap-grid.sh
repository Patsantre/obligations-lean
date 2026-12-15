#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
"${LAKE:-lake}" env lean --stdin <<'LEAN'
import Lean.Elab.Command
import Audit.BookBandsOverlap
import Audit.BookBandsCross
open Lean
open Obligations Obligations.Surety Obligations.Surety.Deadline
open Obligations.Audit.BookBands Obligations.Audit.BookBands.Overlap
open Obligations.Audit.BookChronology
def times : List Moment := [⟨10,0⟩,⟨12,0⟩,⟨12,1⟩,⟨12,2⟩,⟨13,0⟩]
def portions := [(0,0),(0,4),(0,12),(4,16),(8,20),(12,20),(0,20)]
def inputs := times.bind fun d => portions.map fun p => action d p.1 p.2
def expected (xs : List (Submission Nat String)) (inclusive : Bool) :=
  ((List.range 20).filter fun j => xs.any fun f =>
    f.portion.first ≤ 80+j && 80+j < f.portion.past &&
    (f.filedOn < 12 || (f.filedOn == 12 && f.withinDay.getD 0 ≤ (if inclusive then 1 else 0)))).length
run_cmd do
  let mut count := 0
  let mut loose := 0
  for a in inputs do
    for b in inputs do
      let xs := [a,b]
      let p := exactPart xs
      let s := bounds xs
      unless p.confirmed == expected xs false && upper p == expected xs true &&
          lo 20 s ≤ p.confirmed && upper p ≤ hi 20 s do
        throwError "Ошибка в паре {count}"
      if lo 20 s < p.confirmed || upper p < hi 20 s then loose := loose + 1
      count := count + 1
  unless count == 1225 && loose > 0 do throwError "Неполный прогон"
  logInfo m!"Проверено пар {count}, краткий диапазон строго шире в {loose} случаях"
LEAN
