#!/usr/bin/env bash
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookFillReceiptCases
import Audit.BookDiagnosisInside
import Audit.BookDiagnosisScreen
open Obligations.Audit BookDiagnosis Paragraphs

def rowNo (n : Paragraph) : Nat :=
  n.2.val + match n.1 with
    | .notion => 0
    | .performance => 6
    | .security => 32
    | .succession => 60
    | .liability => 76
    | .termination => 92

def runGroup (g : Group) : IO Unit := do
  let big := Int.ofNat (2^80)
  let mut mask := 0
  for d in [-big,-11,-1,0,1,15,29,30,31,50,big] do
    let ok := screen d g
    unless ok == screen d g.reverse && ok == screen d (g ++ g) do
      throw (IO.userError "order or repetition")
    mask := mask * 2 + (if ok then 1 else 0)
  IO.println mask

def main : IO Unit := do
  let rows := Inside.docket BookFill.ChargeTests.endDate 8 ([] : BookChronology.Lawsuits String String)
  let g := rows.map (fun q => q.2.1)
  unless (g.map rowNo) == List.range 105 do throw (IO.userError "registry")
  runGroup g
  for i in [:105] do
    runGroup (g.filter fun n => rowNo n != i)
  for i in [:105] do
    for j in [i+1:105] do
      runGroup (g.filter fun n => rowNo n != i && rowNo n != j)
LEAN
"${LAKE:-lake}" env lean --run "$tmp/Grid.lean" >"$tmp/out" || { head -12 "$tmp/out";exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import combinations,chain
from pathlib import Path
import sys
rows=iter(Path(sys.argv[1]).read_text().splitlines())
registry=[(c,n) for c,count in enumerate([6,26,28,16,16,13],1) for n in range(1,count+1)]
deltas=[-2**80,-11,-1,0,1,15,29,30,31,50,2**80]
shares={b for b,p in ((b,50-b) for b in range(31)) if 0<=p<=420}
counts=[0,0]
for removed in chain.from_iterable(combinations(registry,k) for k in range(3)):
    active=set(registry)-set(removed)
    bits=0
    for d in deltas:
        # §20 constrains the bank share. §22 fixes the balance at zero here.
        allowed={(d+0)} if (3,22) in active else shares
        ok=(3,20) not in active or bool(allowed & shares)
        bits=2*bits+ok
        counts[int(ok)]+=1
    assert int(next(rows))==bits,removed
assert next(rows,None) is None and sum(counts)==61226 and counts[0]==6*(1+103+103*102//2),counts
print('inside61226',sum(counts),*counts)
PY
