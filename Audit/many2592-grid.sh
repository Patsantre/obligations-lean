#!/usr/bin/env bash
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookManyExamples
open Obligations.Audit.BookAcrossPayments
open Obligations.Audit.BookManyExamples
open Obligations.Audit.BookManySolver
open Obligations.Audit.BookEditionsTests (doc)
open Obligations.Audit.BookAfterCut (Policy)
def menu : List Question :=
  [restricted .left,bridge .one,bridge .two,restricted .right,
    ⟨[pVersion issue,sVersion issue],50,300⟩,
    ⟨[mVersion [doc 3 700 [(9,300),(9,900)]]],0,500⟩]
def render (r : Policy) (ps : List (Example × Nat)) (a : Slot → Question) : String :=
  match cachedReport r ps a slots with
  | none => "-"
  | some bs =>
    let summary := String.intercalate "," (bs.map fun b => s!"{b.1}-{b.2}")
    summary ++ (if cachedCompatible r ps a slots pinned then "+" else "!")
def main : IO Unit := do
  for ps in [[],recorded] do
    for x in menu do
      for y in menu do
        for v in menu do
          for w in menu do
            let a := fun i : Slot => match i with
              | .left => x | .one => y | .two => v | .right => w
            IO.println (render .common ps a ++ " " ++ render .ordered ps a)
LEAN
"${LAKE:-lake}" env lean --run "$tmp/Grid.lean" > "$tmp/results" || { head "$tmp/results";exit 1; }
python3 - "$tmp/results" <<'PY'
from itertools import product,combinations
from functools import lru_cache
import sys
rows=open(sys.argv[1]).read().splitlines()
assert len(rows)==2592,len(rows)
# Direct enumeration. Rounding to the grid in either direction preserves
# comparisons and all endpoints, since each input is divisible by 50.
def key(cap,day,claim):
    if day==7:return cap,0,0,claim
    return cap,max(0,claim-(1000-cap)),claim,0
p,m,s=[key(c,7,500) for c in (300,350,450)]
menu=[([p],300,300),([p,m],0,500),([m,s],0,500),([s],200,200),([p,s],50,300),
      ([key(350,3,300),key(350,3,900)],0,500)]
def le(x,y,ordered):
    return all(a<=b for a,b in zip(x,y)) if ordered else x==y
def legal(x,n):
    c,l,h,t=x
    return min(c,l)<=n<=min(c,h+t)
@lru_cache(None)
def choices(i,prior,ordered):
    keys,lo,hi=menu[i]
    return [n for n in range(lo,hi+1,50) if all(legal(x,n) and
        (not prior or ((n<=200 or not le(x,m,ordered)) and
                       (200<=n or not le(m,x,ordered)))) for x in keys)]
@lru_cache(None)
def pair(i,j,n,k,ordered):
    return all((n<=k or not le(x,y,ordered)) and (k<=n or not le(y,x,ordered))
               for x in menu[i][0] for y in menu[j][0])
@lru_cache(None)
def brute(group,prior,ordered):
    possible=[]
    pairs=list(combinations(range(len(group)),2))
    for ns in product(*(choices(i,prior,ordered) for i in group)):
        if all(pair(group[i],group[j],ns[i],ns[j],ordered) for i,j in pairs):
            possible.append(ns)
    if not possible:return '-'
    bounds=[(min(v),max(v)) for v in zip(*possible)]
    assert tuple(v[0] for v in bounds) in possible and tuple(v[1] for v in bounds) in possible
    pinned=any(v[0]==300 and v[-1]==200 for v in possible)
    return ','.join(f'{l}-{u}' for l,u in bounds)+('+' if pinned else '!')
counts=[0,0]
triple=0
for line,(prior,*entries) in zip(rows,product(range(2),*([range(6)]*4))):
    group=tuple(entries)
    expected=[brute(group,prior,r) for r in (False,True)]
    assert line.split()==expected,(line,expected,prior,group)
    counts=[x+int(y!='-') for x,y in zip(counts,expected)]
    if expected[0]=='-' and all(brute(t,prior,False)!='-' for t in combinations(group,3)):
        triple+=1
assert triple>0
print('many2592',len(rows),'common',counts[0],'ordered',counts[1],'missed_by_triples',triple)
PY
