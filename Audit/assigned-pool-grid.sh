#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
"${LAKE:-lake}" env lean --stdin <<'LEAN'
import Lean.Elab.Command
import Audit.BookOrderMixedInterAgainstPoolTests
open Obligations Obligations.Audit Obligations.Audit.BookFill
open Sales.Timed.OrderAudit.Timeline Sales.Timed.OrderAudit.Timeline.Mixed
open Proceedings Interleave TimedReplay.Against TimedReplay.Against.Pool
open TimedReplay.Against.Pool.Examples
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192

def three (x y z : Nat) : Batch String :=
  let d := race x y
  let source := fun k : Target String =>
    if k.contract = "заём" then Examples.original "Г" 3 "заём" else d.register k
  ⟨d.counter,source,[second y,issue "С" "заём" "Г" 5 z,first x]⟩

def checkThree (es : List (String × Nat)) (z : Report String) : Bool := Id.run do
  let mut left := 500
  for (id,cap) in es do
    let amount := min left cap
    if outcome id z != some amount then return false
    left := left - amount
  return combined z == some (500-left)

run_cmd do
  let mut count := 0
  for x in [0,1,199,300,501] do
    for y in [0,200,299,499,500] do
      for z in [1,100,300,400,700] do
        let p := ("А",x)
        let q := ("Б",y)
        let s := ("С",z)
        for es in [[p,q,s],[p,s,q],[q,p,s],[q,s,p],[s,p,q],[s,q,p]] do
          let order := es.map (fun v => delivery v.1 (Cases412.day 5))
          unless checkOrder (three x y z) order (checkThree es) do
            throwError "Три адресата, очередь {repr es}"
          count := count + 1
  unless count == 750 do throwError "Не все очереди"
  Lean.logInfo m!"Три разных приобретателя, сверено {count} очередей"

run_cmd do
  let mut count := 0
  for lo in [0,1,99,199,200,201,300,499,500,700] do
    for size in [1,100,200,300] do
      for start in [0,1,199,200,201,300,400,499] do
        let f := overlap lo (lo+size)
        let ns := f.requests.map fun q =>
          if q.notice.id == "А" then q else
            {q with notice := {q.notice with active := {q.notice.active with extent := .part ⟨start,500⟩}}}
        let available := 500 - max 200 start
        let live := lo+size - max 200 lo
        let take := min available live
        unless checkOrder {f with requests := ns} [] (amounts 200 take) do
          throwError "Участок {lo}, размер {size}, встречный долг с {start}, ожидалось {take}"
        count := count+1
  unless count == 320 do throwError "Не все участки"
  Lean.logInfo m!"Два последовательных приобретателя, проверено {count} пар участков"

def otherRequest (cap : Nat) :=
  let q := issue "Б" "поставка" "В" 6 cap
  let k := Setoff.Claim.ofInstallments "возврат-2" "рубль" (Cases412.counterDebt 1)
  {q with notice := {q.notice with active := k},basis := {q.basis with counter := k.target,id := "основание-2"}}
def different (share x y : Nat) : Batch String :=
  let f := {Examples.original "Н" 1 "поставка" with scope := {principal := .amount share},more := [(2,⟨Cases412.resale,none⟩)]}
  let book := Cases412.book 1
  let counter := BatchLiabilityTests.duty "возврат-2" (Cases412.counterDebt 1)
  ⟨{book with duties := counter :: book.duties},fun _ => f,[otherRequest y,issue "А" "поставка" "Н" 3 x]⟩

run_cmd do
  let mut count := 0
  for share in [1,199,200,499,500,501,750,1000] do
    for x in [0,1,199,300,500,800] do
      for y in [0,1,200,300,500,800] do
        let firstPart := min share (min x 500)
        let secondPart := min (share-firstPart) (min y 500)
        let test := fun z => outcome "А" z == some firstPart && outcome "Б" z == some secondPart &&
          sum (first 300).notice.passive.target z == firstPart+secondPart
        unless checkOrder (different share x y) [] test do
          throwError "Уступлено {share}, пределы {x}, {y}, случай {count}"
        count := count + 1
  unless count == 288 do throwError "Неполный перебор"
  Lean.logInfo m!"Два встречных требования, проверено {count} распределений"
LEAN
