#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookPactRegisterComplete
open Obligations Obligations.Audit BookPactRegister
open BookRemedyRegister (exampleFile)
open BookChoiceGroups (Bill single)

def entry (id : Nat) (who : String) (b sent : Bool) : Bank :=
  ⟨id,"Д","RUB",who,⟨3,2,if b then 2 else 1,if sent then 1 else 0,
    by decide,by cases b <;> decide,by cases b <;> cases sent <;> decide⟩⟩

def sample (i : Nat) : Case :=
  let bit := fun k => (i / (2^k)) % 2 == 1
  let name := if i < 16 then "Б" else if i < 32 then "А" else if i < 48 then "К"
    else if i < 64 then "В" else "Б"
  let a := entry 2 "А" (bit 0) (bit 1)
  let b := entry 3 name (bit 2) (bit 3)
  let nextBank := match i with
    | 64 => {b with id := 0}
    | 65 => {b with id := 1}
    | 66 => {b with id := 2}
    | 67 => {b with debtor := "Х"}
    | 68 => {b with unit := "EUR"}
    | 69 => {b with holder := "Д"}
    | 70 => {b with holder := "старший"}
    | _ => b
  let goal := match i with
    | 72 => "Д" | 73 => "А" | 74 => "К" | 75 => "старший"
    | 76 => "Б" | _ => "Х"
  let es := if i == 78 then [b,a] else if i == 79 then [] else [a,nextBank]
  (one.1,⟨es,i == 77,i == 71,fun w => w == goal⟩)

def streams : List BookPactRegister.Stream :=
  [[],[("А",1)],[("Б",1)],[("А",1),("А",1)],[("А",2)],[("К",2)],
   [("К",3)],[("В",1),("А",1)],[("Д",1)],[("старший",1)],[("Х",0)],[("Б",1),("К",2),("А",1)]]

def encode (x y : Case) (zs : BookPactRegister.Stream) :=
  let test := post 15 (exampleFile 6) none Bill single [] [] x [y]
  (test false zs).toNat + 2*(test true zs).toNat

def main : IO Unit := do
  for i in List.range 80 do
    let x := sample i
    let t := totalsOf x.2
    IO.println s!"{(feasible x.2).toNat} {t.senior} {t.junior} {t.pending}"
    for j in List.range 80 do
      let y := sample j
      IO.println (streams.foldl (fun k zs => 4*k + encode x y zs) 0)
LEAN
"${LAKE:-lake}" env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head -10 "$tmp/out";exit 1; }
python3 - "$tmp/out" <<'PY'
from collections import Counter
import sys
rows=iter(open(sys.argv[1]))
def snapshot(i):
    # Each item is (holder, opening, paid, promised, transferred).
    name=['Б','А','К','В','Б'][i//16]
    if i in [69,70]: name='Д' if i==69 else 'старший'
    items=[('К',11,6,5,3)]
    if i!=79:
        items.extend([('А',3,2,1+(i&1),(i>>1)&1),(name,3,2,1+((i>>2)&1),(i>>3)&1)])
    directed={72:'Д',73:'А',74:'К',75:'старший',76:'Б'}.get(i,'Х')
    valid=not 64<=i<=71 and sum(e[3] for e in items)<=8
    # Independently move one unit at a time.
    rights=Counter({'старший':8})
    left=Counter()
    members={'старший'}
    for w,opening,paid,share,sent in items:
        members.add(w)
        rights[w]+=opening
        for _ in range(paid):rights[w]-=1
        left[w]+=share
        for _ in range(sent):
            rights['старший']-=1
            rights[w]+=1
            left[w]-=1
    # Keep role totals separate even for malformed data where the senior is also listed as junior.
    senior=8-sum(t for w,o,p,s,t in items)
    total=[senior,sum(rights.values())-senior,sum(left.values())]
    if valid:
        assert senior==rights['старший']
        assert sum(total[:2])==8+sum(o-p for w,o,p,s,t in items)
    return valid,total,(rights,left,members,directed if directed in members else None)
streams=[[],[('А',1)],[('Б',1)],[('А',1),('А',1)],[('А',2)],[('К',2)],
    [('К',3)],[('В',1),('А',1)],[('Д',1)],[('старший',1)],[('Х',0)],[('Б',1),('К',2),('А',1)]]
def accepts(account,payments):
    rest=account[1].copy()
    for w,n in payments:
        rest[w]-=n
        if rest[w]<0:return False
    return True
counts=[0]*4
cases=list(map(snapshot,range(80)))
for i,(ok,t,x) in enumerate(cases):
    assert list(map(int,next(rows).split()))==[int(ok),*t],i
    for j,(yes,u,y) in enumerate(cases):
        expected=0
        for zs in streams:
            summary=ok and yes and t==u and accepts(x,zs) and accepts(y,zs)
            code=int(summary)+2*int(summary and x==y)
            counts[code]+=1
            expected=4*expected+code
        got=int(next(rows))
        assert got==expected,(i,j,got,expected)
assert next(rows,None) is None and sum(counts)==76800 and counts[2]==0
print("pactregister76800",*counts)
PY
