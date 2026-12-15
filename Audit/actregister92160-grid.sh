#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookActRegisterComplete
open Obligations Obligations.Audit BookActRegister UnilateralExercise
open BookRemedyRegister (exampleFile)
open BookChoiceGroups (Bill single)

def version (i : Nat) (alt : Bool) : Version :=
  let who := i % 4
  let law : StatutoryRight := match i / 4 % 3 with
    | 0 => .none
    | 1 => .mandatory
    | _ => .dispositive
  let bits := i / 12
  let flag := fun (k : Nat) => bits / (2 ^ k) % 2 == 1
  let del : Delivery := match bits / 256 with
    | 0 => .undelivered
    | 1 => .received 5
    | _ => .deemedDelivered 7
  let g : Grant := ⟨law,flag 0,flag 1,flag 2,if flag 3 then 2 else 0,if flag 4 then 7 else 0⟩
  let r : UnilateralConsistency.Reading := if alt then .plenum54 else .sarbash
  if flag 7 then .annual g.agreedFee g.noticeDays (del.day.getD 6 + who) r
  else if who == 3 then .personal g del (flag 5) alt
  else
    let b : BusinessRelation := match who with
      | 0 => .both
      | 1 => .actorOnly
      | _ => .addresseeOnly
    .ordinary ⟨⟨"Д","А","Б",b,fun _ => g⟩,⟨(),del,flag 5,flag 6⟩⟩ r

def code : Plan → String
  | none => "-"
  | some (d,n) => s!"{d}/{n.getD 99}"

def main : IO Unit := do
  for i in List.range 9216 do
    let v := version i false
    for w in [version i true,Version.annual 7 2 5 .sarbash] do
      for l in [some 5,some 6,some 7,some 8,none] do
        let a := check 15 (exampleFile 6) none Bill single [] [] (sample v) [sample w] true (12,15) l
        IO.println s!"{a} {code (plan v)} {code (plan w)} {(first (plan v) (plan w)).getD 99}"

LEAN
"${LAKE:-lake}" env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head -10 "$tmp/out";exit 1; }
python3 - "$tmp/out" <<'PY'
import sys
rows=iter(open(sys.argv[1]))
counts=[0]*4
def plan(i,alt):
    who,law,b=i%4,i//4%3,i//12
    t=[None,5,7][b>>8]
    wait=2 if b&8 else 0
    fee=7 if b&16 else 0
    if b&128:return ((t or 6)+who+wait,fee),True
    valid=not (who==3 and fee)
    clause=(b&5)==5 and (who in (0,2) or b&2 or (who==3 and alt))
    if t is None or not b&32 or not (law or clause):return None,valid
    if who:fee=0
    if fee and (law==1 or b&64):fee=0 if alt else 99
    return (t+wait,fee),valid
def code(p):return '-' if p is None else '%d/%d'%p
for i in range(9216):
    p,a=plan(i,False)
    for q,b in [plan(i,True),((7,7),True)]:
        first=99 if p==q else min(v[0] for v in (p,q) if v)
        for end in [5,6,7,8,100]:
            ok,x,y,t=next(rows).split()
            assert (x,y,int(t))==(code(p),code(q),first),(i,x,y,t,p,q)
            possible=a and b and all(v is None or v[0]>5 for v in (p,q))
            match=possible and (p==q or end<first)
            assert (ok=='true')==match,(i,end,ok,p,q)
            counts[0 if not possible else 1 if p==q else 2 if match else 3]+=1
assert not list(rows) and sum(counts)==92160
print('actregister92160',*counts)
PY
