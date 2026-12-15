#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookAccessoryCutsComplete
open Obligations Obligations.Audit Security BookAccessoryCuts BookAccessory PluralObligation

def bundle (a b mode : Nat) : Sources Nat 2 2 :=
  ⟨fun i => if i = 0 then a else b,fun i j =>
    let method : Method :=
      if i = 0 then (if j = 0 then .pledge else .retention)
      else if j = 0 then .surety else
        match mode with
        | 0 => .securityPayment
        | 1 => .independentGuarantee
        | 2 => .penalty
        | _ => .pledge
    ⟨if i = 1 ∧ j = 1 ∧ mode = 3 then 2 else 1,method,
      decide (i ≠ 0 ∨ j ≠ 1 ∨ mode ≠ 1),some (if i = j then 3 else 2),true,true⟩⟩

def main : IO Unit := do
  for a in [0,2,5] do
    for b in [0,1,4] do
      for mode in [:4] do
        for face in [3,5,6,8] do
          for allowed in [0,3,8] do
            for principal in [2,3,5] do
              for back in [0,10,12,14] do
                let doc : BookLodgeTrace.File :=
                  {BookDepositCuts.reversed with principal := principal,events :=
                    if back = 0 then [] else [(10,.debtorAsks),(back,.refundDebtor)]}
                for lapse in [false,true] do
                  let s := policy doc face 13 (bundle a b mode) lapse
                  let bal := balance doc face 13
                  for early in [false,true] do
                    let p : Position Nat Nat := ⟨1,1,0,if early then .restitution else .contract,
                      bal,if early then bal/2 else bal,by split <;> omega⟩
                    let top := BookAccessoryCuts.limit p s allowed
                    let mask := (List.range 16).foldl (fun acc k =>
                      let x := fun (i j : Fin 2) => k / 2^(i.val*2+j.val) % 2
                      let valid := BookSharedMatrix.every 2 fun i =>
                        decide (sumMembers 2 (x i) ≤ s.assets i) &&
                        BookSharedMatrix.every 2 fun j => decide (x i j ≤ capacity p (s.terms i j))
                      10*acc + (if valid && decide (total x ≤ min p.due allowed)
                                then top-total x+1 else 0)) 0
                    IO.println s!"{top} {mask}"

LEAN
"${LAKE:-lake}" env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head -10 "$tmp/out";exit 1; }
python3 - "$tmp/out" <<'PY'
import sys,itertools,functools
rows=iter(open(sys.argv[1]))
count=prior=extensions=overlap=0
@functools.lru_cache(None)
def options(a,b,mode,cap,closed):
    limits=(3,0 if mode==1 else 2,2,3 if mode==0 else 0)
    if closed:
        limits=(0,0,0,0)
    plans=[p for p in itertools.product(*(range(v+1) for v in limits))
           if sum(p)<=cap and p[0]+p[1]<=a and p[2]+p[3]<=b]
    top=max(map(sum,plans))
    mask=hits=checks=0
    for k in range(16):
        prev=tuple((k>>i)&1 for i in range(4))
        more={sum(p)-sum(prev) for p in plans if all(x<=y for x,y in zip(prev,p))}
        assert more==set(range(len(more)))
        mask=mask*10+len(more)
        hits+=bool(more)
        checks+=len(more)
    return top,mask,hits,checks,min(sum(limits),cap)>top
for a,b,mode,face,allowed,principal,back,lapse,early in itertools.product(
        [0,2,5],[0,1,4],range(4),[3,5,6,8],[0,3,8],[2,3,5],[0,10,12,14],range(2),range(2)):
    def balance(day):
        return max(0,face-(principal if day>=10 and (not back or day<back) else 0))
    closed=lapse and any(balance(t)==0 for t in range(10,14))
    due=balance(13)//(1+early)
    top,mask,hits,checks,excess=options(a,b,mode,min(due,allowed),closed)
    actual=tuple(map(int,next(rows).split()))
    assert actual==(top,mask),(a,b,mode,face,allowed,principal,back,lapse,early,actual,top,mask)
    count+=1
    prior+=hits
    extensions+=checks
    overlap+=excess
assert count==20736 and next(rows,None) is None
print("accessorycuts",count,prior,extensions,overlap)
PY
