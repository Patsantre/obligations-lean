#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookRiskCutsComplete
open Obligations Obligations.Audit BookRiskCuts BookAssetCuts ClaimTransfer

def main : IO Unit := do
  for l in [false,true] do
    for e in [false,true] do
      for p in [false,true] do
        for bad in [false,true] do
          let n := if bad then 2 else 1
          let c := match check l e p n with
            | .ok (.reviewed,[]) => 0
            | .ok (.reviewed,[.insufficient]) => 1
            | _ => 99
          let u := match demand l e p n last with
            | .ok (some ⟨4,5,.perform x⟩) => x
            | .ok none => 0
            | _ => 99
          IO.println (match report l e p with
            | .ok (d,x,a,b,h) => s!"{c} {u} {d} {x} {a} {b} {h}"
            | _ => "error")
          for d in [:3] do
            for z in [:3] do
              for f in [:9] do
                for net in [:9] do
                  IO.println (if BookRiskCuts.accept e p bad d z f net then 1 else 0)
          for a in [:14] do
            for b in [:8] do
              for r in [:9] do
                IO.println (match quote l e p n a b r with
                  | .ok (x,y) => s!"{x} {y}"
                  | .error .loss => "loss"
                  | .error .allocation => "allocation"
                  | _ => "error")
LEAN
"${LAKE:-lake}" env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head -10 "$tmp/out";exit 1; }
python3 - "$tmp/out" <<'PY'
import sys,itertools
rows=iter(open(sys.argv[1]))
count=valid=0
def same(*v):
    global count
    count+=1
    real=next(rows).strip()
    assert real==' '.join(map(str,v)),(count,real,v)
for l,e,p,bad in itertools.product(range(2),repeat=4):
    left=(1-e)*(1-p)
    owing={max(e+q-p,0) for q in range(2-e)}
    same(bad,left,left,p,min(owing),max(owing),p)
    for d,z,f,net in itertools.product(range(3),range(3),range(9),range(9)):
        ok=(d==left and z in owing and f==5*bad and net==bad*(12-4-3))
        same(int(ok))
        valid+=ok
    for a,b,r in itertools.product(range(14),range(8),range(9)):
        extra=max(a-b,0)
        if not bad: same(0,0)
        elif r>extra: same("loss")
        elif r>5: same("allocation")
        else: same(5,extra-r)
assert next(rows,None) is None and count==27808 and valid==20
print('riskcuts',count,valid)
PY
