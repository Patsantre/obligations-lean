#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookSharedMatrixTest
open Obligations.PluralObligation Obligations.Audit.BookMatrix Obligations.Audit.BookSharedMatrix
open Obligations.Audit.BookJointBasis (Fact trade Side)

def post (j : Fin 3) (u : Nat) : Matrix 2 3 :=
  fun a b => if a.val = u / 3 ∧ b = j then u%3 else 0

def bit (b : Bool) := if b then 1 else 0
def encode (z : Matrix 2 3) :=
  [z 0 0,z 0 1,z 0 2,z 1 0,z 1 1,z 1 2].foldl (fun u k => u*6+k) 0

def flag (n : Nat) : Fact :=
  match n%3 with
  | 0 => none
  | 1 => some false
  | _ => some true

def business (n : Nat) : Side Fact :=
  ⟨some false,some false,flag n,flag (n/3)⟩

def facts (n : Nat) : Facts :=
  ⟨flag n,business (n/3),business (n/27)⟩

def main : IO Unit := do
  for t in [:6] do
    for a in [:t+1] do
      for b in [:t+1] do
        for c in [:t-b+1] do
          let r : Vector 2 := fun i => if i.val = 0 then a else t-a
          let s : Vector 3 := fun j => if j.val = 0 then b else if j.val = 1 then c else t-b-c
          for u in [:6] do
            for v in [:6] do
              for w in [:6] do
                let x := post 0 u
                let y := post 1 v
                let z := post 2 w
                let ps := [x,y,z]
                let ok := test r s ps
                let pairwise := test r s [x,y] && test r s [x,z] && test r s [y,z]
                let out := if ok then encode (make r s ps) else 0
                IO.println s!"{bit ok} {bit (determined r s ps)} {bit pairwise} {out}"
  for a in [:243] do
    for b in [:243] do
      let qs := [facts a,facts b]
      IO.println (8*bit (can qs .several .several) + 4*bit (can qs .several .solidary) +
        2*bit (can qs .solidary .several) + bit (can qs .solidary .solidary))
LEAN
"${LAKE:-lake}" env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head -10 "$tmp/out";exit 1; }
python3 - "$tmp/out" <<'PY'
import sys,itertools
rows=iter(open(sys.argv[1]))
count=ok=unique=triples=none=several=0
for t in range(6):
    for a in range(t+1):
        for b in range(t+1):
            for c in range(t-b+1):
                col=(b,c,t-b-c)
                plans=[p+tuple(y-x for x,y in zip(p,col)) for p in itertools.product(*(range(y+1) for y in col)) if sum(p)==a]
                for args in itertools.product(range(6),repeat=3):
                    filters=[{p for p in plans if p[3*(k//3)+j]>=k%3} for j,k in enumerate(args)]
                    good=set.intersection(*filters)
                    pairs=all(x&y for x,y in itertools.combinations(filters,2))
                    valid,forced,pair,code=map(int,next(rows).split())
                    assert (valid,forced,pair)==(bool(good),len(good)==1,pairs),(t,a,b,c,args,good,pair)
                    if valid: assert tuple((code//6**i)%6 for i in reversed(range(6))) in good
                    else: assert not code
                    count+=1
                    ok+=valid
                    unique+=forced
                    triples+=pairs and not valid
def worlds(a):
    xs=[[(0,1),(0,),(1,)][a//3**j%3] for j in range(5)]
    return set(itertools.product(*xs))
files=[worlds(a) for a in range(243)]
for x in files:
    for y in files:
        seen=0
        for whole,d,e,c,f in x&y:
            seen|=8>>(2*(whole or (d and not e))+(whole or (c and not f)))
        assert int(next(rows))==seen
        none+=not seen
        several+=bool(seen&8)
        count+=1
assert count==116505 and triples>0 and next(rows,None) is None
print("sharedmatrix116505",count,ok,unique,triples,none,several)
PY
