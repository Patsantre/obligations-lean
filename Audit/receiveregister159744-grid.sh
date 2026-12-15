#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookReceiveRegisterComplete
open Obligations Obligations.Audit BookReceiveRegister ProperRecipient RecipientPayment
open BookReceipt (Route)
open BookRemedyRegister (exampleFile)
open BookChoiceGroups (Bill single)

def status : Nat → Authority
  | 0 => .unauthorized
  | 1 => .authorized
  | 2 => .formerPower true .neitherKnewNorShouldHaveKnown
  | 3 => .formerPower false .neitherKnewNorShouldHaveKnown
  | 4 => .formerPower false .knew
  | _ => .formerPower true .shouldHaveKnown

def basis : Nat → ShownBasis
  | 0 => .simplePaperFromAgent
  | 1 => .paperDirectFromCreditor
  | 2 => .authorizedInContract
  | 3 => .assertionOnly
  | 4 => .creditorInPerson
  | 5 => .legallyEstablishedAuthority
  | 6 => .authorityFromCircumstances
  | _ => .otherStatutoryExceptionWithProof

def path (a : Authority) : Nat → Route
  | 0 => route a 1 false
  | 1 => route a 0 true
  | 2 => ⟨⟨2,1500⟩,a,[⟨3,1000⟩],by decide,by simp⟩
  | _ => ⟨⟨2,1500⟩,a,[⟨8,1500⟩],by decide,by simp⟩

def version (i : Nat) : Version :=
  let a := status (i % 6)
  let j := i / 6
  let k := j / 32
  let bit := fun (m : Nat) => k / 2^m % 2 == 1
  let p : Presentation :=
    {basis := basis (j%8),identityProvedOn := if bit 2 then some 1 else none,
     generalProofRight := bit 3, procedure := if bit 4 then .statutory else .agreedChannel,
     confirmedByCreditorOn := if bit 0 then some 1 else none,
     notarizedPowerShownOn := if bit 1 then some 7 else none, agreedConfirmationOn := some 2}
  ⟨path a (j/8%4),p,if bit 5 then some 1 else none,true⟩

def number (e : Entry) : Nat :=
  (e.waited.toNat + 2*e.notarial.toNat) * 1000000000000 +
    e.shown*100000000 + e.liberal*10000 + e.common.getD 9999

def main : IO Unit := do
  for i in List.range 12288 do
    let v := version i
    for d in List.range 10 do
      IO.print s!"{number (entry v d)} "
    for w in [{v with route := route v.route.authority 1 true},
              {v with route := {v.route with authority := .unauthorized}},
              {v with papers := {v.papers with basis := .authorizedInContract}}] do
      let a := check 15 (exampleFile 6) none Bill single [] [] (sample v) [sample w] true (12,15) none
      IO.print s!"{a} "
    IO.println ""

LEAN
"${LAKE:-lake}" env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head -10 "$tmp/out";exit 1; }
python3 - "$tmp/out" <<'PY'
import sys
rows=iter(open(sys.argv[1]))
counts=[0]*3
gaps=asks=waiting=0
for i in range(12288):
    a=i%6
    j=i//6
    b=j%8
    path=j//8%4
    k=j//32
    def series(a,b,path):
        amounts=[[(3,1000),(4,500)],[(2,300),(3,700),(4,500)],[(3,1000)],[(8,1500)]][path]
        def one(d):
            seen=sum(n for t,n in amounts if t<=d)
            x=1500 if a in (1,2) and d>=2 else seen
            y=1500 if a==3 and d>=2 else x
            agreed=not k&16
            missing=not ((k&1 and d>=1) or (k&2 and d>=7))
            extra=b==0 and (d<2 if agreed else missing)
            ask=extra and not agreed
            other=k&8 and (not(k&4 and d>=1) or b==3 and missing)
            wait=bool(d==1 and k&32 and (extra or other))
            return (wait+2*ask)*10**12+x*10**8+y*10**4+(x if x==y else 9999)
        return [one(d) for d in range(10)]
    r=next(rows).split()
    base=series(a,b,path)
    assert list(map(int,r[:10]))==base,(i,r,base)
    gaps+=sum(x%10000==9999 for x in base)
    asks+=sum(x//10**12>=2 for x in base)
    waiting+=sum(x//10**12%2 for x in base)
    for t,v in enumerate([(a,b,0),(0,b,path),(a,2,path)]):
        ok=base[3]//10**8%10000==1000 and base==series(*v)
        assert r[10+t]==str(ok).lower(),(i,t,r)
        counts[t]+=ok
assert not list(rows)
print('receiveregister159744',*counts,gaps,asks,waiting)
PY
