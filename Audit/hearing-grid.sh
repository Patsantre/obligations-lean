#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
"${LAKE:-lake}" env lean --stdin <<'LEAN'
import Audit.BookTraceTestSix
open Obligations Obligations.Audit Obligations.Audit.BookFill
open Obligations.Audit.BookFill.Intake Obligations.Audit.BookFill.Intake.OriginTrace
open BookChronology BookReadings
def testForm (_ : Unit) := Examples.paperwork (15,false)
def filingAt (d n : Nat) : Lawsuits String String :=
  [{ChargeTests.suit with atTime := ⟨d,0⟩, principalClaimed := n}]
def req (d n : Nat) := requestList testForm (fun _ : Unit => ()) (fun _ => filingAt d n) ()

def inside (d n : Nat) : Bool :=
  match d with
  | 3 => 200 ≤ n && n ≤ 500
  | 6 => n == 500
  | 7 => n ≤ 500
  | _ => n == 0

def checkHearingPair (d e a b : Nat) :=
  testSix testForm (fun _ => false) (fun _ : Bool => ())
    (fun i => filingAt (if i then e else d) 500) (fun i => if i then b else a)
    (fun money => money () .untouched == 100) [()] [false,true]

run_cmd do
  let mut count := 0
  for d in [3,6,7,8] do
    for e in [3,6,7,8] do
      for a in [0,199,200,350,500,501,18446744073709551616] do
        for b in [0,199,200,350,500,501,18446744073709551616] do
          let expected := inside d a && inside e b && (d != e || a == b)
          unless checkTargets (fun i : Bool => req (if i then e else d) 500)
              (fun i => if i then b else a) [false,true] == expected do
            throwError "Ошибка интервалов {d} {e} {a} {b}"
          count := count + 1
  for (d,e,a,b,ok) in [(7,7,350,350,true),(7,7,0,500,false),(3,7,200,0,true),
      (3,7,199,0,false),(3,3,200,500,false),(6,8,500,0,true),(6,8,500,1,false),
      (7,7,500,500,true),(7,7,0,0,true),(7,7,501,501,false)] do
    unless checkHearingPair d e a b == ok do
      throwError "Ошибка совместной проверки {d} {e} {a} {b}"
  if testSix bankExample (fun _ => false) (fun _ : Unit => false) (fun _ => [])
      (fun _ => 0) (fun _ => true) [false,true] [()] then
    throwError "Пропущен банковский конфликт"
  Lean.logInfo m!"Проверено {count} пар назначений, 10 полных проверок и банковский конфликт"
LEAN
