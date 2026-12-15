#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookExaminationTests
open Obligations.IndependentGuarantee Obligations.IndependentGuarantee.Presentation Obligations.Audit.BookExamination

def main : IO Unit := do
  for i in [:4096] do
    let mut xs := []
    for j in [:3] do
      let code := i / 16^j % 16
      let opt := if code < 8 then some true else none
      let a := code%8
      let how := if a == 6 then Delivery.unproved else if a == 7 then .notDelivered else .received ⟨13+a,1⟩
      xs := {Obligations.Audit.BookFiling.extra with accompaniesRequest := opt, sent := ⟨12,2⟩, delivery := how} :: xs
    let f := Obligations.Audit.BookFiling.dossier
    let r := {Obligations.Audit.BookFiling.base with additions := xs}
    let file := {f with caseData := {f.caseData with filings := some [r]}}
    match Examination.schedule file r.main.demand ⟨18,3⟩ with
    | .error .enclosuresUnproved => IO.println 99
    | .ok .awaiting => IO.println 7
    | .ok .receiptUnproved => IO.println 6
    | .ok (.running t _) => IO.println (t.day-13)
    | _ => throw (IO.userError "unexpected result")
  for i in [:512] do
    let mut events := []
    for j in [:3] do
      let bits := i / 8^j % 8
      let acts := [Examination.Task.notify,.copyRequest,.copyAnnex 1 0].enum.filter
        (fun s => bits / 2^s.1 % 2 == 1)
      events := message ⟨12+j,1⟩ (acts.map Prod.snd) :: events
    match waiting events with
    | .ok todo => IO.println (todo.map (fun x => match x with | .notify => 0 | .copyRequest => 1 | _ => 2))
    | _ => throw (IO.userError "unexpected notice")
LEAN
lake env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
import json
unknown=0
for i in range(4096):
    opts=[i//16**j%16 for j in range(3)]
    known=[0]+[v for v in opts if v<8]
    maybe=[v-8 for v in opts if v>=8]
    outcomes={max(known+[x for x,b in zip(maybe,choice) if b]) for choice in product([0,1],repeat=len(maybe))}
    unknown+=len(outcomes)>1
    assert int(next(results))==(99 if len(outcomes)>1 else outcomes.pop()),i
for i in range(512):
    todo=[j for j in range(3) if not any((i>>(3*t+j))&1 for t in range(1+(j==2),3))]
    assert json.loads(next(results))==todo
assert not list(results)
print("4096 schedules,",unknown,"unresolved, 512 notices OK")
PY
