#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookThirdRegisterComplete
open Obligations Obligations.Audit BookThirdRegister ThirdPartyPayment RecipientPayment
open BookRemedyRegister (exampleFile)
open BookChoiceGroups (Bill single)

def flag (i j : Nat) := i / (2^j) % 2 == 1
def kind : Nat → Circumstance
 | 0 => .absent
 | 1 => .existsButNotKnowable
 | _ => .creditorKnewOrShouldKnow

def choice (i : Nat) : Version :=
  let h := i / 9
  let p : Proposal := ⟨flag h 0,kind (i%3),kind (i/3%3),flag h 1,flag h 2,flag h 3⟩
  let b : SarbashBasis := match h / 128 with
    | 0 => .independentUncompensatedInterest
    | 1 => .dischargesOwnDebt
    | _ => .agreedGift
  sample p b (flag h 4) (flag h 5) (flag h 6)

def tag (e : Option AmountOnDay) := e.elim 0 (fun x => 10000*x.day+x.amount)
def claim (x : Balance) (f : Nat) :=
  let r := recover x f
  r.toOriginal * 100000000 + r.toPerformer * 10000 + r.unused
def main : IO Unit := do
  for i in List.range 3456 do
    let v := choice i
    let g := grounds v.proposal
    let c := parties v
    IO.print s!"{g.required} {g.listed} {g.refusalDefault} {g.additional} {c.concurrent} "
    for j in [i,i+144-(2*((i/144)%2))*144,i+288-(2*((i/288)%2))*288] do
      IO.print s!"{check 15 (exampleFile 6) none Bill single [] [] (trial v) [trial (choice j)] true (12,15) none} "
    for d in List.range 8 do
      let z := events v d
      IO.print s!"{tag z.1} {tag z.2.1} {tag z.2.2.1} {tag z.2.2.2} "
    IO.println ""
  for a in [ProperRecipient.Authority.unauthorized,.formerPower false .neitherKnewNorShouldHaveKnown] do
    for b in [false,true] do
      for m in [0,1] do
        let u := {BookReceiveRegister.base with route := BookReceiveRegister.route a m b}
        for d in List.range 6 do
          let r := chain u .independentUncompensatedInterest d
          for f in List.range 3201 do
            IO.println s!"{claim r.1 f} {claim r.2 f}"

LEAN
"${LAKE:-lake}" env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head -10 "$tmp/out";exit 1; }
python3 - "$tmp/out" <<'PY'
import sys
rows=iter(open(sys.argv[1]))
counts=[0]*3
more=diff=total=0
for i in range(3456):
    vals=next(rows).split()
    assign,risk,h=i%3,i//3%3,i//9
    late,personal,proper,neighbor,bar,ret,direct=[bool(h&2**k) for k in range(7)]
    law=proper and not personal and (late or assign>0 or risk>0)
    author=law or (proper and not personal and neighbor and assign==0 and not late)
    default=law and (late or assign==2 or risk==2)
    expected=[author,law,default,law!=author,direct]
    more+=law!=author
    assert vals[:5]==[str(x).lower() for x in expected],(i,vals,expected)
    for j in range(3):
        ok=h<128 and (j==0 or not author)
        assert vals[5+j]==str(ok).lower(),(i,j,vals,ok)
        counts[j]+=ok
        total+=1
    for d in range(8):
        z=20900 if d>=4 and not bar else 0
        p=30900 if d>=3 and (not ret or d<6) else 0
        expected=[z*law,z*author,p*law,p*author]
        assert list(map(int,vals[8+d*4:12+d*4]))==expected,(i,d,vals,expected)
        total+=1
def allocate(n,f):
    seller=min(3000-n,f)
    payer=min(n,f-seller)
    return seller*10**8+payer*10**4+(f-seller-payer)
for gap in range(2):
    for split in range(2):
        for m in range(2):
            for d in range(6):
                paid=1500 if d>=4 else 1000 if d==3 else 300 if split and m==0 and d==2 else 0
                broad=1500 if gap and d>=2 else paid
                for f in range(3201):
                    x,y=map(int,next(rows).split())
                    assert x==allocate(paid,f) and y==allocate(broad,f)
                    assert (x!=y)==(paid!=broad and f>1500)
                    diff+=x!=y
                    total+=1
assert not list(rows) and total==191664
print('thirdregister191664',*counts,more,diff)
PY
