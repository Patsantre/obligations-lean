#!/usr/bin/env bash
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookFindingExample
open Obligations Obligations.Audit Obligations.Audit.BookFinding
open IndependentGuarantee.BeneficiaryLiability
def inputs : List Finding :=
  [15,16,18,20].bind fun day =>
    [none,some 400,some 401].bind fun amount =>
      [[],[Basis.unjustifiedDemand],[BookAnnex.doc],a.grounds,b.grounds,c.grounds].map
        fun gs => ⟨⟨day,1⟩,gs,amount⟩
def main : IO Unit := do
  for x in inputs do
    for y in inputs do
      let fs := [x,y]
      let label := match actual fs BookBankGap.actual.cut with
        | .error .findingUnknown => "missing"
        | .error .conflictingEvidence => "conflict"
        | .ok f => s!"{f.knownAt.day} {f.payableAnyway.getD 999} {decide (Basis.unjustifiedDemand ∈ f.grounds)} {decide (BookAnnex.doc ∈ f.grounds)}"
        | _ => "unexpected"
      let outcome := match run fs with
        | .ok (i,j) => s!"{i} {j}"
        | .error .findingUnknown => "missing"
        | .error .conflictingEvidence => "conflict"
        | .error .attribution => "shares"
        | .error .causalAmount => "causality"
        | _ => "unexpected"
      IO.println s!"{label} {outcome}"

LEAN
LEAN_PATH=.lake/build/lib lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out";exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys

from collections import Counter
lines=open(sys.argv[1]).read().splitlines()
assert len(lines)==5184,len(lines)
inputs=list(product([15,16,18,20],[None,400,401],['','d','a','da','ad','ada']))
counts=Counter()
fixed=0
for line,(x,y) in zip(lines,product(inputs,repeat=2)):
    visible=[i for i in [x,y] if i[0]<=19]
    if not visible:
        label=result='missing'
    else:
        day=max(i[0] for i in visible)
        latest=[i for i in visible if i[0]==day]
        pairs={(amount,frozenset(gs)) for _,amount,gs in latest}
        if len(pairs)>1:
            label=result='conflict'
        else:
            if len(set(latest))>1: fixed+=1
            amount,gs=pairs.pop()
            label=f"{day} {amount if amount is not None else 999} {str('d' in gs).lower()} {str('a' in gs).lower()}"
            if not gs: result='0 0'
            elif amount is None: result='causality'
            elif amount!=400: result='shares'
            else: result=f"{15+3*('a' in gs)} {35+7*('d' in gs)}"
    counts[result]+=1
    assert line==label+' '+result,(x,y,line,label,result)
assert fixed==54
print('findings5184',len(lines),'false_conflicts_removed',fixed,dict(counts))
PY
