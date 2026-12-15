#!/usr/bin/env bash
# Each argument holds one cumulative reimbursement and the principal's share.
set -euo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/History.lean" <<'LEAN'
import Audit.BookRawTests
import Audit.BookSharedRangePlan
open Obligations.Audit.BookSharedHistory (review pool)
open Obligations.Audit.BookRaw (checked)
open Obligations.IndependentGuarantee.BeneficiaryLiability (Shares)
open Obligations.Audit.BookVariable (Data amounts)
open Obligations.Audit.BookUnified Obligations.Audit.BookSemantic
open Obligations.Audit.BookBeneficiary (Point)

def readPoint (s : String) : Option Point := do
  let [x,y] := s.splitOn "," | none
  return ⟨← x.toNat?,← y.toNat?⟩

def showPoint (p : Point) := s!"({p.reimbursed}, {p.attributable})"

def readData (s : String) : Option Data := do
  let [paid,loss,received,charge,fixed] := s.splitOn "," | none
  let pinned ← if fixed == "?" then some none else some <$> fixed.toNat?
  return ⟨← paid.toNat?,← loss.toNat?,← received.toNat?,← charge.toNat?,pinned⟩

def readReport (s : String) : Option (Data × Shares) := do
  let [paid,loss,received,charge,bank,principal,surety] := s.splitOn "," | none
  let d : Data := ⟨← paid.toNat?,← loss.toNat?,← received.toNat?,← charge.toNat?,none⟩
  return (d,⟨← bank.toNat?,← principal.toNat?,← surety.toNat?⟩)

def main (args : List String) : IO UInt32 := do
  if let "shared" :: groups := args then
    if groups.isEmpty then
      IO.eprintln "Нужен хотя бы один журнал."
      return 2
    let some xs := groups.mapM (fun group => (group.splitOn "/").mapM readPoint) | do
      IO.eprintln "Передайте каждый журнал отдельным аргументом, например 410,25/412,27"
      return 2
    match review xs with
    | none =>
      for i in [:xs.length] do
        if let some rows := xs.get? i then
          unless chronological ⟨0,0⟩ rows do
            IO.eprintln s!"Журнал {i+1} нарушает условия хронологии или сумм."
      return 1
    | some false =>
      for (p,q) in conflicts (pool xs) do
        IO.eprintln s!"Несовместимы {showPoint p} и {showPoint q}."
      return 1
    | some true =>
      IO.println s!"Общие допустимые доли банка в потере {solutions (pool xs)}."
      return 0
  if let "report" :: params :: rows := args then
    let some (d,shares) := readReport params | do
      IO.eprintln "Ожидаются выплата, потеря, возмещение, ответственность банка и три доли потери."
      return 2
    let some xs := rows.mapM readPoint | do
      IO.eprintln "Ожидаются пары сумм через запятую"
      return 2
    if shares.surety != 0 then
      IO.eprintln "Для ненулевой доли поручителя нужна другая модель распределения."
      return 1
    if shares.bank + shares.principal != d.loss then
      IO.eprintln "Сумма долей не совпадает с потерей."
      return 1
    let some (v,_) := checked d.paid d.loss d.received d.charge (some shares) xs | do
      IO.eprintln "Распределение несовместимо с суммами или историей возмещения."
      return 1
    IO.println s!"Расчёт подтверждает распределение. Разница {v}."
    return 0
  if let mode :: params :: rows := args then
    if mode == "case" || mode == "common" then
      let some d := readData params | do
        IO.eprintln "Ввод через запятую — выплата, потеря, возмещение, ответственность банка, доля принципала или ?"
        return 2
      let ranges := if mode == "common" then do
          let histories ← rows.mapM (fun group => (group.splitOn "/").mapM readPoint)
          pure (Obligations.Audit.BookSharedRange.summary d histories)
        else do
          let history ← rows.mapM readPoint
          pure (amounts d history)
      let some result := ranges | do
        IO.eprintln "Ожидаются пары сумм через запятую. В режиме common разделяйте записи журнала знаком /."
        return 2
      let some (l,u) := result | do
        IO.eprintln "Записи несовместимы друг с другом или суммами либо нарушена очередность внутри журнала."
        return 1
      IO.println s!"Доля банка в потере от {l+d.charge} до {u+d.charge}."
      IO.println s!"Доля принципала от {(d.loss : Int)-u-d.charge} до {(d.loss : Int)-l-d.charge}."
      IO.println s!"Доля банка за вычетом дополнительной ответственности от {l} до {u}."
      return 0
  let some xs := args.mapM readPoint | do
    IO.eprintln "Ожидаются пары натуральных чисел через запятую, например 410,25 420,30"
    return 2
  IO.println "Дело общего плана. Выплата 450, возмещение 420, потеря 50."
  if !chronological ⟨0,0⟩ xs then
    for p in lateRows xs do
      IO.println s!"Возмещение больше 420 в записи {showPoint p}."
    for (p,q) in conflicts xs do
      IO.println s!"Несовместимы {showPoint p} и {showPoint q}."
    if (solve xs).isSome then IO.println "Суммы совместимы, но нарушена очередность записей."
    return 1
  IO.println s!"Допустимые доли банка в потере {solutions xs}."
  if openShare xs then IO.println "Распределение остаётся открытым."
  else IO.println s!"Единственная доля принципала {50 - answer xs}."
  return 0
LEAN
LEAN_PATH=.lake/build/lib lean --run "$tmp/History.lean" "$@"
