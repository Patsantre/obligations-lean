#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookSolidaryCutsComplete
open Obligations Obligations.Audit BookSolidaryCuts

def victim : Nat → Fin 3
  | 0 => 0
  | 1 => 1
  | _ => 2

def scenario (p pattern status : Nat) : Series 3 3 1 :=
  {series with
   log := [.money (.demand 0 20),.money (.judgment 0 20),.money (.satisfied 0 p),
     .personal 0 .periodExpires,.personal 0 .limitationPleaded,.periodOpen 0,
     .personal 1 .invalidityEstablished,.common true,.common false]
   scope := fun a j => a == 0 || (a == 1 && j != 0) || (a == 2 && j != 2)
   rows := fun _ => {ask 3 2 [0,1,2] with expected :=
     match pattern with | 0 => none | 1 => some true | _ => some false}
   confirmed := fun a => status == 1 && a == 0
   excluded := fun a => status == 2 && a == 1}

def query (d i a : Nat) : Question 3 3 :=
  ⟨d,⟨victim i,12,if a == 3 then [⟨0,0⟩,⟨1,2⟩] else [⟨victim i,victim a⟩]⟩,none⟩

def bit (v : Bool) := if v then 1 else 0

def main : IO Unit := do
  for p in [0,1,8,9,19,20,21] do
    for pattern in [:3] do
      for status in [:3] do
        let s := scenario p pattern status
        for d in [:10] do
          for i in [:3] do
            for a in [:4] do
              let q := query d i a
              let yes := possible 20 s q true
              let no := possible 20 s q false
              let grants := decideRows 20 s ⟨[q,query 3 1 1],[query 4 0 0]⟩
              let stable := passesTest 20 s (largest 20 s (noneAsked 3 3)) q
              let mode := bit yes + 2*bit no + 4*bit grants + 8*bit (consistent 20 s && stable)
              IO.println s!"{remaining 20 s d} {bit (base 20 s q)} {mode}"
LEAN
"${LAKE:-lake}" env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head -10 "$tmp/out";exit 1; }
python3 - "$tmp/out" <<'PY'
import sys,itertools
rows=iter(open(sys.argv[1]))
count=gap=forced=failed=inconsistent=joint=0
for p,pattern,status in itertools.product([0,1,8,9,19,20,21],range(3),range(3)):
    def base(d,i):
        return (d<3 or p<=8) and not (d==5 and i==0 or d>=7 and i==1 or d==8)
    def passAt(bits,d,i,filings):
        return base(d,i) and not any(j==i and bits[a] and (a==0 or a==1 and i!=0 or a==2 and i!=2) for j,a in filings)
    models=[]
    for bits in itertools.product([False,True],repeat=3):
        if p>20 or (status==1 and not bits[0]) or (status==2 and bits[1]): continue
        earlier=passAt(bits,3,2,[(2,0),(2,1),(2,2)])
        if pattern and earlier!=(pattern==1): continue
        models.append(bits)
    for d,i,a in itertools.product(range(10),range(3),range(4)):
        filings=[(i,a)] if a!=3 else [(0,0),(1,2)]
        positive=[bits for bits in models if passAt(bits,d,i,filings)]
        yes=bool(positive)
        no=len(positive)<len(models)
        extra=any(passAt(b,3,1,[(1,1)]) and not passAt(b,4,0,[(0,0)]) for b in positive)
        expected=(20 if d<3 else max(0,20-p),int(base(d,i)),yes+2*no+4*extra+8*(yes and not no))
        actual=tuple(map(int,next(rows).split()))
        assert actual==expected,(p,pattern,status,d,i,a,actual,expected)
        count+=1
        gap+=yes and no
        forced+=yes and not no
        failed+=no and not yes
        inconsistent+=not models
        joint+=extra
assert count==7560 and gap+forced+failed+inconsistent==count and next(rows,None) is None
print("solidarycuts7560",count,gap,forced,failed,inconsistent,joint)
PY
