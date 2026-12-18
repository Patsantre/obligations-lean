#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookPackageCutsComplete
open Obligations Obligations.Audit BookPackageCuts BookAssetCuts BookIncomingCuts
def main : IO Unit := do
  for e in [false,true] do
    for p in [false,true] do
      for prior in [false,true] do
        for bad in [[],[101],[102],[101,102]] do
          for sep in [none,some false,some true] do
            IO.println (match positions e p prior bad sep with
              | .ok (some h,q,some .replacement,d) => s!"{h} {q} 7 {d}"
              | .ok (some h,q,some .originalOnly,d) => s!"{h} {q} 1 {d}"
              | _ => "error")
      for c in [:12] do
        for a in [:12] do
          IO.println (match inheritance e p c a with
            | .ok (d,some x) => s!"{d} {x}"
            | .error .capacity => "capacity"
            | _ => "error")
          IO.println (match (file false false false).pledgeProceeds (collateral e p) 11 ⟨c,a⟩ last last with
            | .ok z => z
            | _ => 99)
      for n in [:13] do
        IO.println (match applyOffset e p n with
          | some s => s!"{s.principalLeft} {s.counterLeft}"
          | none => "error")
      for g in [:4] do
        for s in [:4] do
          for cap in [:4] do
            for spent in [:4] do
              for n in [:4] do
                for x in [:2] do
                  for y in [2,3] do
                    for z in [:2] do
                      for w in [:2] do
                        IO.println (if BookPackageCuts.accept e p g s cap spent n x y z w then 1 else 0)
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
bits=range(2)
for e,p in itertools.product(bits,repeat=2):
    b=(1-e)*(1-p)
    for prior,bad,sep in itertools.product(bits,[[],[101],[102],[101,102]],[None,False,True]):
        moves=lambda i: not bad or sep and i not in bad
        same(7 if moves(102) else 1,3,7 if moves(101) else 1,b)
    for c,a in itertools.product(range(12),repeat=2):
        if a>c: same("capacity")
        else: same(b,min(b,c-a))
        same(min(int(p),max(c-a,0)))
    for n in range(13):
        used=min(1-p,n)
        same(1-used,3-used)
    for g,s,c,a,n in itertools.product(range(4),repeat=5):
        used=min(1-e,n)
        goal=(1-used,3-used,min(p,max(g-s,0)),min(1,c-a))
        for row in itertools.product(bits,[2,3],bits,bits):
            ok=(c>=1 and c>=a and goal==row)
            valid+=ok
            same(int(ok))
assert next(rows,None) is None and count==66836 and valid==2304
print('packagecuts',count,valid)
PY
