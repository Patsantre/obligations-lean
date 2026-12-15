#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
# Семь непересекающихся диапазонов по четыре значения первой суммы.
check_archive_range() {
  local first="$1" last=$(( $1 + 4 ))
  "${LAKE:-lake}" env lean --stdin <<LEAN
import Audit.BookArchiveTests
namespace Obligations.Audit.BookFill.ArchiveIntake.Tests
open BookReadings
set_option maxRecDepth 8192
set_option maxHeartbeats 50000000 in
run_cmd do
  let mut count := 0
  for x in [$first:$last] do
    for y in [12:40] do
      let req := fun i : Bool => if i then ask x else ask y
      for u in [true,false] do
        for v in [true,false] do
          let lock := fun i : Bool => if i then u else v
          let expected := !(u && v) || x == y
          let pass := validate db req sarbash lock [false,true]
          unless pass == expected do throwError "Неустойка {x} и {y}, фиксация {u} и {v}"
          count := count + 1
  unless count == 448 do throwError "Неполная проверка"
  Lean.logInfo m!"Для [$first,$last) проверено {count} сочетаний двух сумм и обязательности их сохранения"
end Obligations.Audit.BookFill.ArchiveIntake.Tests
LEAN
}
jobs_to_wait=()
for first in 12 16 20 24 28 32 36; do
  check_archive_range "$first" &
  jobs_to_wait+=("$!")
done
status=0
for job in "${jobs_to_wait[@]}"; do
  wait "$job" || status=1
done
exit "$status"
