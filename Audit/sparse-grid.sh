#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
"${LAKE:-lake}" env lean --stdin <<'LEAN'
import Audit.BookSparseGrid
open Obligations.Audit.BookFill.Sparse.Payments
open Chain Node

def sample (tags : Node → Nat) (left right : Nat) : Node → Episode Nat
  | a => item (tags a) 0 left
  | b => item (tags b) 0 10
  | c => item (tags c) 0 10
  | d => item (tags d) right (10-right)

def brute (tags : Node → Nat) (left right : Nat) :=
  let values := List.range 11
  values.any fun u => values.any fun v =>
    let amount (i : Node) := if tags i == 0 then u else v
    amount a ≤ left && amount b == amount c && right ≤ amount d

def reordered := [d,c,b,a,d,b]
theorem allNodes (i : Node) : i ∈ reordered := by cases i <;> simp [reordered]

run_cmd do
  let mut count := 0
  let mut conflicts := 0
  for bits in List.range 16 do
    let tags : Node → Nat := fun i =>
      let place := match i with | a => 1 | b => 2 | c => 4 | d => 8
      (bits / place) % 2
    for left in List.range 11 do
      for right in List.range 11 do
        let expected := brute tags left right
        let docs := sample tags left right
        let pass := check docs nodes
        unless pass == expected && check docs reordered == pass do
          throwError "Связи {bits}, границы {left} и {right}, ожидалось {expected}, получено {repr pass}"
        count := count + 1
        if !expected then conflicts := conflicts + 1
  for i in nodes do
    unless fast (archive 8 ∘ omit i) three enumerated == some true do throwError "Тройка"
  for date in [8,11] do
    let dated := fun i => if i == b then {archive 8 i with day := date} else archive 8 i
    unless (fast dated nodes cover).isNone do throwError "Неверная дата"
  let early := fun i => {archive 2 i with cut := ⟨8,0⟩}
  unless (fast early nodes cover).isNone do throwError "Срез до платежа"
  Lean.logInfo m!"Архивов {count}, несовместимы {conflicts}. Проверены повторы, перестановки, четыре тройки и три нарушения хронологии"
LEAN
