#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookEarlyTests
open Obligations.TimingOfSale Obligations.Audit.BookEarly
def showTime : Option TenderTiming → String
  | none => "?"
  | some .permittedEarly => "P"
  | some .earlyWithoutRight => "R"
  | some .withinPeriod => "W"
  | some .afterDeadline => "L"

def main : IO Unit := do
  for x in [false,true] do
    for y in [false,true] do
      for a in [none,some Source315.law,some .otherLegalAct,some .terms,some .nature] do
        for b in [none,some CommercialPermission.custom,some (.fromSource .law),
            some (.fromSource .otherLegalAct),some (.fromSource .terms),some (.fromSource .nature)] do
          for day in [:11] do
            IO.println (showTime (timing ⟨a,b⟩ ⟨x,y⟩ ⟨6,8,by decide⟩ day))
  for shift in [:5] do
    let w : Starts := ⟨fun _ n => n-shift,fun _ n => by dsimp; omega,fun _ x y h => by dsimp; omega⟩
    for p in [EarlyPolicy.ordinary none,.ordinary (some .terms),.betweenBusinesses none,
        .betweenBusinesses (some .custom)] do
      for cap in [:35] do
        for day in [5,6,7,8,9] do
          IO.println ((exampleResult w p cap day).getD 999)
LEAN
lake env lean --run "$tmp/Grid.lean" > "$tmp/results" || { head "$tmp/results"; exit 1; }
python3 - "$tmp/results" <<'PY'
from itertools import product
from pathlib import Path
import sys
results = iter(Path(sys.argv[1]).read_text().splitlines())
regimes = posts = 0
for x,y,a,b,d in product(range(2),range(2),range(5),range(6),range(11)):
    ordinary = "R" if a else "P"
    business = "P" if b else "R"
    if d>8: expected="L"
    elif d>=6: expected="W"
    elif x==y: expected=business if x else ordinary
    elif ordinary==business: expected=ordinary
    else: expected="?"
    actual=next(results)
    assert expected==actual,(x,y,a,b,d,actual,expected)
    regimes+=1
for shift,p,cap,d in product(range(5),range(4),range(35),range(5,10)):
    first = 30-10
    free = sum(v for last,v in [(5,50),(8,50)] if d>=last-shift) - first
    passes = p in (0,3) or free + cap >= 60
    expected = 100-first-60 if passes else 999
    actual = int(next(results))
    assert expected==actual,(shift,p,cap,d,actual,expected)
    posts+=1
assert next(results,None) is None
print('regimes',regimes,'payments',posts)
PY
