#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookPaperCutsComplete
open Obligations Obligations.Audit BookPaperCuts BookAssetCuts ClaimTransfer Defences

def groups : List Sheets :=
  [[],[original],[message],[original,message],[original,original],
   [sheet doc 5 (tick 7),message],[{original with form := some .copy},message],
   [original,sheet info 4 ⟨51,1⟩],[{original with deal := 92},message]]

def tag : Except Defences.Problem Outcome → Nat
  | .ok .preserved => 1
  | .ok .laterGround => 2
  | .ok .own => 3
  | .ok .noTitle => 4
  | _ => 99

def main : IO Unit := do
  for b in [false,true] do
    for n in [:6] do
      for d in [:6] do
        for xs in groups do
          for k in [:3] do
            for y in [:7] do
              for z in [:7] do
                IO.println (if accepts b n d xs k [y] [z] then 1 else 0)
    for xs in groups do
      let os := ((inventory xs).outstanding (paidChain b) last).toOption
      IO.println ((os.map List.length).getD 99)
    for x in [:7] do
      let g := ground x
      for v in [assess (paidChain b) (hidden x) 5 last,assess (chain b) g 5 last,
                observed (half b) .retained 2 g,observed (half b) .assigned 5 g] do
        IO.println (tag v)
    for x in [:9] do
      let a := (advice b (tick x)).toOption
      IO.println s!"{(a.map Prod.fst).getD 99} {(a.map (fun p => p.2.length)).getD 99}"
LEAN
"${LAKE:-lake}" env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head -10 "$tmp/out";exit 1; }
python3 - "$tmp/out" <<'PY'
import sys,itertools
rows=iter(open(sys.argv[1]))
count=valid=0
def check(*expected):
    global count
    got=next(rows).strip()
    assert got==' '.join(map(str,expected)),(count,expected,got)
    count+=1
for first,second in [(6,4),(2,8)]:
    missing=[2,1,1,0,1,1,1,1,1]
    for n,d,m,k,y,z in itertools.product(range(6),range(6),missing,range(3),range(7),range(7)):
        ok=d>0 and n==d and k==m and all(y<=t for t in [first,second]) and any(z>t for t in [first,second])
        check(int(ok))
        valid+=ok
    for m in missing:
        check(m)
    for x in range(7):
        test=1 if x<=min(first,second) else 2
        for v in [test,test,3,test]:
            check(v)
    for x in range(9):
        check(5 if x>=second else 4 if x>=first else 2,int(x>=second and x<first))
assert count==95348 and next(rows,None) is None
print('papercuts',count,valid)
PY
