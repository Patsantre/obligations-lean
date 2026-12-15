#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
"${LAKE:-lake}" env lean --stdin <<'LEAN'
import Lean.Elab.Command
import Audit.BookGroundTriple
open Obligations.Audit Obligations.Audit.BookFill Obligations.Audit.BookSanctionTests
open BookFill.ChargeTests
set_option maxHeartbeats 1500000000
set_option maxRecDepth 8192
run_cmd do
  let mut good := 0
  for big in [false,true] do
    let paid := if big then 700 else 300
    let limit := if big then 300 else 500
    for claim in [0,1,299,300,301,499,500,550,699,700,701,800,1000,1200,2000] do
      let xs := [{suit with principalClaimed := claim}]
      for v in List.range 551 do
        let hit := BookGround.admits big xs v
        let pass := min limit (claim-paid) ≤ v && v ≤ min limit claim
        if hit != pass then throwError "остаток {big} {claim} {v}"
        if hit then good := good+1
  Lean.logInfo m!"Проверено 16530 сумм, достижимы {good}, исключены {16530-good}"
run_cmd do
  let mut good := 0
  for caseId in [0,1,2] do
    let terms := if caseId == 0 then policy else if caseId == 1 then pending else tiny
    for x in none :: (List.range 42).map some do
      for delta in none :: (List.range 33).map (fun n => some (Int.ofNat n - 1)) do
        let ok := Origin.check105 (ctx terms) BookBankGap.actual x delta
        let expected := match caseId with
          | 0 => x == some 16
          | 1 => x.any (fun n => decide (12 ≤ n ∧ n ≤ 39))
          | _ => x.isNone
        let bank := delta.all (fun n => decide (0 ≤ n ∧ n ≤ 30))
        if ok != (expected && bank) then throwError "санкция {caseId} {x} {delta}"
        if ok then good := good+1
  Lean.logInfo m!"Проверено 4386 сочетаний санкции и банковской разницы, принято {good}"
LEAN
