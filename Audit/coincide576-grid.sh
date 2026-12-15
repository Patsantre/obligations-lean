#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookCoincideReorganization
open Obligations Obligations.Audit BookCoincide ClaimTransfer Confusion
def status : Death.Arrears String → String
  | .noneDue => "zero"
  | .claim p n => s!"{p}/{n}"
  | .awaitingApplicants n => s!"wait/{n}"
  | .estate n => s!"estate/{n}"
  | .identityUnresolved n => s!"gap/{n}"
  | .extinguishedByIdentity n => s!"end/{n}"
def line (x : Share String) := s!"{x.debtor}/{x.creditor}/{x.remaining}"
def main : IO Unit := do
  let rules : List IdentityRule := [.ordinary,.unresolved,.byNature "условие",.byStatute "условие"]
  for paid in [0,40,100] do
    for cut in [20,140] do
      for day in [11,12,18,134,135,141] do
        let x := application "супруг" day true
        for apps in [[x],[application "дочь" day true],[application "дочь" day false],[x,x]] do
          for rule in rules do
            match review 100 paid cut apps rule with
            | .ok s => IO.println s!"{status s.record} {s.rights.length}"
            | .error _ => IO.println "error"
  for part in [10,40,75] do
    for m in [["Д","К"],["Д","Ф"],["К","Ф"],["Д","К","Ф"]] do
      for registered in [false,true] do
        for rule in rules do
          match combine m registered part rule with
          | .ok o => IO.println s!"{o.extinguished}|{String.intercalate "," (o.shares.map line)}|{String.intercalate "," ((disclosed o).map line)}"
          | .error (.title .merger) => IO.println "gap"
          | .error _ => IO.println "error"
LEAN
LEAN_PATH=.lake/build/lib lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
import json
n=union=extinguished=preserved=errors=0
for paid,cut,day,app,rule in product([0,40,100],[20,140],[11,12,18,134,135,141],range(4),range(4)):
    amount=100-paid
    if not amount: expected='zero 0'
    elif not (12<=day<=min(134,cut)) or app==2: expected=('wait/' if cut<134 else 'estate/')+str(amount)+' 0'
    elif app==1: expected=f'дочь/{amount} 1'
    else: expected=['end','gap','супруг','супруг'][rule]+f'/{amount} 0'
    out=next(results).strip()
    assert out==expected,(paid,cut,day,app,rule,out,expected)
    n+=1
for part,m,registered,rule in product([10,40,75],['ДК','ДФ','КФ','ДКФ'],[False,True],range(4)):
    def after(p): return 'П' if registered and p in m else p
    shares=[(after('Д'),after('Ф'),part),(after('Д'),after('К'),100-part)]
    raw=[(d,c,v) for d,c,v in shares if d!=c]
    merged=sum(v for d,c,v in shares if d==c)
    def fmt(xs): return ','.join(f'{d}/{c}/{v}' for d,c,v in xs)
    if rule==1 and merged:
        expected='gap'
        errors+=1
    else:
        expected=f'{merged if rule==0 else 0}|{fmt(raw if rule==0 else shares)}|{fmt(raw)}'
        extinguished+=int(merged>0 and rule==0)
        preserved+=int(merged>0 and rule>=2)
    out=next(results).strip()
    assert out==expected,(part,m,registered,rule,out,expected)
    union+=1
assert next(results,None) is None
print('coincide576',n,'merger',union,'extinguished',extinguished,'preserved',preserved,'unresolved',errors)
PY
