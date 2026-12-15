#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
"${LAKE:-lake}" env lean --stdin <<'LEAN'
import Lean.Elab.Command
import Audit.BookOrderMixedInterAgainstPoolLiveSplitRoundAgendaFlowTitleTests
open Obligations Obligations.Audit Obligations.Audit.BookFill
open Sales.Timed.OrderAudit.Timeline Sales.Timed.OrderAudit.Timeline.Mixed
open Proceedings Interleave TimedReplay.Against TimedReplay.Against.Pool
open TimedReplay.Against.Pool.Examples
set_option maxHeartbeats 1800000000
set_option maxRecDepth 8192
open Live.Split
open Live.Split.Round
open Live.Split.Round.Agenda
open Live.Split.Round.Agenda.Funds
open Flow.Title
open Flow.Title.Tests (deed key)
open TimedReplay.Titles.Former.NoticeTests (legal)
run_cmd do
  let mut good := 0

  for a in [1,30,70,100,150,199,200,201] do
    for b in [1,30,70,150,200] do
      for c in [1,30,70,150,200] do
        for delta in [0,1,2,3,4] do
          let sa := a-b+c
          let sb := b-c
          let sd := 200-a
          let x := if delta == 1 then sa+1 else if delta == 4 then 1 else max 1 sa
          let y := if delta == 2 then sb+1 else if delta == 4 then 1 else max 1 sb
          let z := if delta == 3 then sd+1 else if delta == 4 then 1 else max 1 sd
          let ok := a ≤ 200 && b ≤ a && c ≤ b && x ≤ sa && y ≤ sb && z ≤ sd
          let ds : List (Instruction String) :=
            [.next,.next,.assign (deed "I" "Д" "А" a),.next,
             .assign (deed "II" "А" "Б" b),.assign (deed "III" "Б" "А" c),
             .route "возврат/1" "А",.route "возврат/2" "Б",.next]
          let res := Flow.Title.solve (Flow.Title.Tests.book x y z) .sarbash2016 ds (legal [])
          if res.isSome != ok then throwError "допуск {a} {b} {c} {delta}"
          if let some w := res then
            unless balance "А" (w.rights key) == sa-x && balance "Б" (w.rights key) == sb-y &&
              balance "Д" (w.rights key) == sd-z && total (w.rights key) == 200-x-y-z &&
              w.actual.map Funds.Transfer.recipient == ["Д","Б","А"] &&
              volume w.actual == x+y+z && due w.core.debts == 450-x-y-z &&
              openAmount w.core.book == 600 do throwError "остатки {a} {b} {c} {delta}"
            good := good+1

  Lean.logInfo m!"Проверено 1000, принято {good}, отклонено {1000-good}"
run_cmd do
  let mut good := 0
  for a in [10,25,40,50,75,90,100,120,150,199] do
    for part in [1,2,3,4,5] do
      let x := a*part/6
      for fraction in [1,2,3,4] do
        let b := max 1 ((a-x)*fraction/4)
        for delta in [0,1,2,3] do
          let sold := if delta == 1 then a-x+1 else b
          let y := if delta == 2 then b+1 else max 1 (b/2)
          let z := if delta == 3 then 201-a else max 1 ((200-a)/2)
          let ds : List (Instruction String) :=
            [.next,.next,.assign (deed "I" "Д" "А" a),.next,.route "возврат/1" "А",
             .assign (deed "II" "А" "Б" sold),.route "возврат/2" "Б",.next]
          let res := Flow.Title.solve (Flow.Title.Tests.book x y z) .sarbash2016 ds (legal [])
          if res.isSome != (delta == 0) then throwError "после платежа {a} {part} {fraction} {delta}"
          if let some w := res then
            unless balance "А" (w.rights key) == a-x-b && balance "Б" (w.rights key) == b-y &&
              balance "Д" (w.rights key) == 200-a-z && total (w.rights key) == 200-x-y-z &&
              volume w.actual == x+y+z && due w.core.debts == 450-x-y-z &&
              openAmount w.core.book == 600 do throwError "частичная выплата {a} {part} {fraction}"
            good := good+1
  Lean.logInfo m!"После выплаты проверено 800, принято {good}, отклонено {800-good}"
LEAN
