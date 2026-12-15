#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookSynallagmaTests
open Obligations.ReciprocalPerformance
open Obligations.Audit.BookSynallagma

def passes (s : Exchange Nat Nat) (j : Journal) (side : Side) (q : Nat) : Nat :=
  match suit s (rules .proportional) j side q 2 with
  | .ok (.passes328 _) => 1
  | _ => 0

def main : IO Unit := do
  for n in [1:7] do
    for p in [1:7] do
      if h : 0 < n ∧ 0 < p then
        let s : Exchange Nat Nat := ⟨0,1,n,p,h.1,h.2,id,id⟩
        for units in [:n+1] do
          for paid in [:n*p+1] do
            let j : Journal := [⟨.provider,1,units⟩,⟨.customer,2,paid⟩]
            let a := protection s (rules .proportional) j .customer .suspend none 2
            let b := protection s (rules .proportional) j .customer .refuse none 2
            let qty := fun (x : Except Issue Protection) => match x with
              | .ok r => r.qty
              | _ => 999
            IO.println s!"{qty a} {qty b}"
            for q in [:n*p+2] do
              IO.println (passes s j .provider q + 2 * passes s j .customer q)
  for a in [:3] do
    for b in [:3] do
      let j : Journal := [⟨.provider,1,2⟩,⟨.provider,3,a⟩,⟨.customer,3,b*10⟩]
      let accepted := match suit sale (rules .proportional) j .provider 10 3 (some refusedHalf) with
        | .ok (.passes328 _) => true
        | _ => false
      let consistent := delivered sale j 3 + 20 ≤ 40 && paid sale j 3 + 20 ≤ 40
      IO.println s!"{accepted} {consistent}"
LEAN
lake env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
import sys
results=iter(open(sys.argv[1]))
cases=checks=residual=bad=0
for n in range(1,7):
    for p in range(1,7):
        for units in range(n+1):
            for cash in range(n*p+1):
                a,b=map(int,next(results).split())
                assert a==b==min(n*p-cash,(n-units)*p)
                assert a+max(0,units*p-cash)==n*p-cash
                cases+=1
                residual+=0<cash-units*p<p
                for q in range(n*p+2):
                    provider=0<q<=units*p-cash
                    customer=0<q<=(cash-units*p)//p
                    assert not(provider and customer)
                    assert int(next(results))==provider+2*customer
                    checks+=1
for a in range(3):
    for b in range(3):
        accepted,consistent=[x=='true' for x in next(results).split()]
        assert accepted==(10+b*10<=20 and b*10+10<=(2+a)*10)
        assert consistent==(a==0)
        bad+=accepted and not consistent
assert next(results,None) is None
print('balances',cases,'claims',checks,'fractional',residual,'withdrawal histories',9,'invalid passing claims',bad)
PY
