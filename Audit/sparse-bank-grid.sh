#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
"${LAKE:-lake}" env lean --stdin <<'LEAN'
import Audit.BookSparseBankCheckRegistry
open Obligations.Audit.BookFill.Sparse.BankRevision
open Obligations.Audit.BookBankGap

-- The two liability amounts are derived from interest 10, overlapping loss 8
-- and other loss 2. Enumerate the shares and amounts separately from accepts.
def trial (limit paid oldPart priorGross : Nat) (holdL holdF : Bool) (diff : Int) :=
  (List.range 4).any fun bank =>
    (List.range 4).any fun principal =>
      bank + principal == 3 && (!holdL || bank == oldPart) &&
      [min limit 12,12].any fun gross =>
        (!holdF || gross == priorGross) &&
        (bank : Int) - ((gross - paid : Nat) : Int) == diff

run_cmd do
  let mut count := 0
  let mut yes := 0
  for limit in [0,1,4,11,12,15] do
    for paid in [0,1,4,12,13] do
      let c := {unresolved with charge := {unresolved.charge with available := some limit, credited := paid}}
      for oldPart in List.range 4 do
        for priorGross in [min limit 12,12] do
          for holdL in [false,true] do
            for holdF in [false,true] do
              for n in List.range 18 do
                let d := (n : Int) - 13
                let pass := accepts c d holdL holdF ⟨oldPart,3-oldPart,0⟩ (priorGross,priorGross-paid)
                unless pass == trial limit paid oldPart priorGross holdL holdF d do
                  throwError "Расхождение {limit} {paid} {oldPart} {priorGross} {holdL} {holdF} {d}"
                count := count + 1
                if pass then yes := yes + 1
  Lean.logInfo m!"Проверено {count}, совместимы {yes}, несовместимы {count-yes}"
LEAN
