#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookPartRegisterComplete
open Obligations Obligations.Audit BookPartRegister
open BookRemedyRegister (exampleFile)
open BookChoiceGroups (Bill single)
open BookTerms (Division)

def rules (i : Nat) : Policy :=
  let rows : List Permission := [⟨500,200,.statute⟩,⟨300,100,.otherLegalAct⟩,⟨300,100,.terms⟩,
    ⟨1,1,.custom⟩,⟨501,400,.nature⟩,⟨100,40,.custom⟩]
  (rows.zip (List.range 6)).filterMap fun z =>
    if i / 2 ^ z.2 % 2 == 1 then some z.1 else none

def small (i : Nat) : Policy :=
  ((List.range 6).filter fun k => i / 2 ^ k % 2 == 1).map fun k =>
    ⟨2 + k / 2, 1 + k % 2,.nature⟩

def code : Finding → Nat
  | .outside => 0
  | .must => 1
  | .may false => 2
  | .may true => 3

def main : IO Unit := do
  for i in List.range 64 do
    for j in List.range 64 do
      for d in [Division.impossible,.together,.divisible] do
        let x := sample ⟨.divisible,rules i⟩
        let w := sample ⟨d,rules j⟩
        IO.println (check 15 (exampleFile 6) none Bill single [] [] x [w] true (12,15) none)
      for n in List.range 6 do
        for a in [false,true] do
          for b in [false,true] do
            IO.println (matchesAll n a (small i) b (small j))
    for a in [false,true] do
      for k in [0,100,200,400,500,700] do
        for take in [false,true] do
          for l in [0,40,100,200,300,501] do
            for pay in [false,true] do
              for safe in [false,true] do
                let ss : List Step := [⟨k,take,true⟩,⟨l,pay,safe⟩]
                let rs := trace a (rules i) 500 ss
                for row in rs do
                  IO.print s!"{code row.1} {row.2} "
                IO.println s!"{received 500 ss} {excess 500 ss}"

LEAN
"${LAKE:-lake}" env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head -10 "$tmp/out";exit 1; }
python3 - "$tmp/out" <<'PY'
import sys,itertools
rows=iter(open(sys.argv[1]))
def read():return next(rows).strip()
def policy(i,table):
    return {pair for k,pair in enumerate(table) if i & 2**k}
table=[(500,200),(300,100),(300,100),(1,1),(501,400),(100,40)]
def evaluate(p,a,n,k,safe):
    if not a or not 0<k<n:return 0
    return 1 if (n,k) in p else 2+int(safe)
def legal(i):
    return {(n,k) for n,k in policy(i,table) if 0<k<n<=500}
small=[policy(i,[(2+k//2,1+k%2) for k in range(6)]) for i in range(64)]
bits=[False,True]
total=equal=joint=must=advised=0
for i in range(64):
    for j in range(64):
        for d in range(3):
            ok=d==2 and legal(i)==legal(j)
            assert read()==str(ok).lower(),(i,j,d)
            joint+=ok
            total+=1
        for n,a,b in itertools.product(range(6),bits,bits):
            ok=all(evaluate(small[i],a,m,k,False)==evaluate(small[j],b,m,k,False)
                   for m in range(n+1) for k in range(m+2))
            assert read()==str(ok).lower(),(i,j,n,a,b)
            equal+=ok
            total+=1
    for a,k,take,l,pay,safe in itertools.product(bits,[0,100,200,400,500,700],bits,[0,40,100,200,300,501],bits,bits):
        n=500
        paid=0
        out=[]
        for x,t,u in [(k,take,True),(l,pay,safe)]:
            z=evaluate(policy(i,table),a,n,x,u)
            must+=z==1
            advised+=z==3
            if t:paid+=x
            n=max(0,500-paid)
            out.extend([z,n])
        out.extend([500-n,max(0,paid-500)])
        assert list(map(int,read().split()))==out,(i,a,k,take,l,pay,safe,out)
        total+=1
assert total==147456 and not list(rows)
print('partregister147456',joint,equal,must,advised)
PY
