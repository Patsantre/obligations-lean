#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookTriggerCutsComplete
open Obligations Obligations.Audit BookTrigger BookDepositCuts BookTriggerCuts

def doc (k : Nat) : BookLodgeTrace.File :=
  match k with
  | 0 => reversed
  | 1 => pendingLog
  | 2 => {issued with principal := 7}
  | _ => BookDepositCuts.log true [(10,.debtorAsks),(10,.refundDebtor)]

def actions (k : Nat) : List PerformanceTerm.Trigger :=
  match k with
  | 0 => []
  | 1 => [⟨some 11,some ⟨14,none⟩⟩]
  | _ => [⟨some 12,none⟩]

def status (t l k : Nat) : BookTriggerCuts.Log lease :=
  match k with
  | 0 => []
  | 1 => [.status ⟨t,l,.failed⟩]
  | 2 => [.status ⟨t,l,.evidenceMissing⟩]
  | _ => [.status ⟨t,l,.met l⟩]

def exercise (d l k : Nat) (strict : Bool) : BookTriggerCuts.Log lease :=
  if k = 0 then [] else [.exercise ⟨delivered d,l,15,d+2,strict⟩ (decide (k = 2))]

def main : IO Unit := do
  for f in [:4] do
    for g in [:3] do
      let hist := track (doc f) 20 (actions g)
      for d in [12,13] do
        for i in [:4] do
          for j in [:4] do
            for b in [:3] do
              for c in [:3] do
                for e in [:3] do
                  let os := status 12 11 i ++ status 15 12 j ++ exercise d 11 b false ++
                    exercise d 11 c true ++ exercise d 12 e true
                  let x := ask d true
                  let mask := [test hist os,test hist (.exercise x true :: os),
                    test hist (.exercise x false :: os)].foldl (fun z k => 2*z+k.toNat) 0
                  IO.println mask

LEAN
"${LAKE:-lake}" env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head -10 "$tmp/out";exit 1; }
python3 - "$tmp/out" <<'PY'
import sys,itertools
rows=iter(open(sys.argv[1]))
counts={0:0,5:0,6:0,7:0}
for f,g,d in itertools.product(range(4),range(3),[12,13]):
    def blocked(t,last):
        return ((f==0 and 10<=t<13 or f==1 and 10<=t) and 10<=last or
                g==1 and 11<=t<14 and 11<=last or g==2 and 12<=t and 12<=last)
    histories=set()
    # At each observed day the largest certified endpoint is below 11, 11 or at least 12.
    for levels in itertools.product([0,11,12],repeat=3):
        def status(day,last):
            if blocked(day,last):
                return 1
            return 3 if max(v for t,v in zip([12,13,15],levels) if t<=day)>=last else 2
        def answer(last,strict):
            return 1+int(last<=d and d+2<=15 and status(15,last)==3 and
                         (not strict or status(d,last)==3))
        histories.add((status(12,11),status(15,12),answer(11,False),answer(11,True),answer(12,True)))
    for wanted in itertools.product(range(4),range(4),range(3),range(3),range(3)):
        options={h[3] for h in histories if all(x==0 or x==y for x,y in zip(wanted,h))}
        mask=4*bool(options)+sum(options)
        actual=int(next(rows))
        assert actual==mask,(f,g,d,wanted,actual,mask)
        counts[mask]+=1
assert sum(counts.values())==10368 and next(rows,None) is None
print('triggercuts',10368,*counts.values())
PY
