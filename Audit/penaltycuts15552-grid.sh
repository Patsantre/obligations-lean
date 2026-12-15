#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookPenaltyCutsComplete
open Obligations Obligations.Audit Penalty BookForfeit BookPenaltyCuts

def main : IO Unit := do
  for n in [:8] do
    for mode in [:3] do
      for ground in [:2] do
        for minimum in [0,2,5] do
          for keep in [:2] do
            for loss in [0,3,5] do
              for paid in [0,1,4] do
                for left in [:6] do
                  let r := if mode = 0 then n else n-1
                  let x := if mode = 0 then none else some (Contribution404.mk (decide (mode = 1)) r)
                  let h : Hearing := ⟨n,x,r,⟨false,false,decide (ground = 1),false,false⟩,minimum,
                    if keep = 0 then .bookGap else .keepMinimum,loss,[⟨paid,left⟩,⟨2,1⟩]⟩
                  let lo := bottom .contract h
                  let hi := top .contract h
                  if valid .contract h && decide (lo ≤ hi) then IO.println s!"{lo} {hi}"
                  else IO.println "-"

LEAN
"${LAKE:-lake}" env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head -10 "$tmp/out";exit 1; }
python3 - "$tmp/out" <<'PY'
import sys,itertools
rows=iter(open(sys.argv[1]))
count=ok=multi=0
for args in itertools.product(range(8),range(3),range(2),(0,2,5),range(2),(0,3,5),(0,1,4),range(6)):
    n,mode,ground,minimum,keep,loss,paid,left=args
    r=max(0,n-int(mode!=0))
    possible=[]
    for k in range(n+1):
        if mode==2:continue
        if not ground or r<=minimum or r==0:
            if k!=r:continue
        elif r==1:
            if not keep or k!=1:continue
        elif not (0<k<r and k>=minimum):continue
        total=k+max(0,loss-k)
        if all(max(0,total-p)==l for p,l in [(paid,left),(2,1)]):possible.append(k)
    line=next(rows).strip()
    actual=[] if line=='-' else list(range(int(line.split()[0]),int(line.split()[1])+1))
    assert possible==actual,(args,possible,line)
    count+=1
    ok+=bool(possible)
    multi+=len(possible)>1
assert multi>0 and count==15552 and next(rows,None) is None
print('penaltycuts',count,ok,multi)
PY
