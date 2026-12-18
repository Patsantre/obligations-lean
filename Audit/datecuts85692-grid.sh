#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookDateCutsComplete
open Obligations Obligations.Audit BookDateCuts BookAssetCuts BookPaperCuts ClaimTransfer Formality

def main : IO Unit := do
  let kinds := [EntryKind.application,.orderToRegister,.registered]
  for k in [:12] do
    IO.println (match (resale k).scheduled purchased (evidence 2 6) last with
      | .ok (some t) => t.withinDay
      | _ => 99)
    for f in [:12] do
      for n in [:12] do
        for r in [:12] do
          IO.println (match marked f n k r with | .ok true => 1 | _ => 0)
          for a in kinds do
            IO.println (if BookDateCuts.accept k f n a r then 1 else 0)
  for law in [false,true] do
    for a in kinds do
      for r in [:12] do
        let file := facts a r
        for b in [:12] do
          for q in [Knowledge.knewOrShouldKnow,.neitherKnewNorShouldKnow,.unresolved] do
            IO.println (match third file law (tick b) q with
              | .ok .noTransfer => 0
              | .ok .informedThirdParty => 1
              | .ok .protectedThirdParty => 2
              | .ok .knowledgeEvidence => 3
              | .ok .registered => 4
              | _ => 99)
        for m in [Medium.paper true,.oral] do
          IO.println (match holder (facts a r m) law (tick 3) last with
            | .ok (5,1,[1,1]) => 1
            | .ok (4,1,[1,0]) => 0
            | _ => 99)
LEAN
"${LAKE:-lake}" env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head -10 "$tmp/out";exit 1; }
python3 - "$tmp/out" <<'PY'
import sys,itertools
rows=iter(open(sys.argv[1]))
count=valid=0
def same(expected):
    global count
    count+=1
    actual=int(next(rows))
    assert actual==expected,(count,actual,expected)
R=range(12)
for k in R:
    same(max(1,k))
    for f,n,r in itertools.product(R,repeat=3):
        same(f<=k and f<=n<=r)
        for a in range(3):
            ok=(max(1,k)==3 and 1<f<=2 and f<=n and 5<n<=6 and a==2 and 8<r<=9)
            same(ok)
            valid+=ok
for law,a,r in itertools.product(range(2),range(3),R):
    for b,q in itertools.product(R,range(1,4)):
        same(0 if b<3 else 4 if a==2 and r<=b else q)
    same(1)
    same(0)
assert next(rows,None) is None and count==85692 and valid==1
print('datecuts',count,valid)
PY
