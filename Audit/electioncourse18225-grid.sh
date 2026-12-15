#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookElectionCourseCross
open Obligations Obligations.Audit BookElectionCourse BookSlot BookStart ChoiceOfPerformance

def span : Nat → Span
  | 0 => ⟨0,0,by decide⟩
  | 1 => ⟨1,1,by decide⟩
  | _ => ⟨0,1,by decide⟩

def life : Nat → Course
  | 0 => ⟨1,2,none,none,by decide,by simp,by simp⟩
  | 1 => ⟨1,2,some 1,some 4,by decide,by simp,by simp⟩
  | 2 => ⟨1,2,some 2,some 2,by decide,by simp,by simp⟩
  | 3 => ⟨1,2,some 3,some 5,by decide,by simp,by simp⟩
  | _ => ⟨1,2,some 4,none,by decide,by simp,by simp⟩

def code (a : List Picked) :=
  (List.range 10).foldl (fun n k =>
    if (k/2,k%2==1) ∈ a then n + 2^k else n) 0

def showState : State → Nat
  | .waiting => 0
  | .claimMain => 1
  | .replacing => 2
  | .discharged => 3

def main : IO Unit := do
  for h in [Holder.debtor,.creditor,.thirdParty] do
    for b in [:5] do
      for n in [:5] do
        for who in [Holder.debtor,.creditor,.thirdParty] do
          for u in [:3] do
            for v in [:3] do
              for w in [:3] do
                for flag in [:3] do
                  let ns : Rows := [⟨span u,⟨.notice who (.received n),false⟩⟩,
                    ⟨span v,⟨.notice .creditor (.received 3),true⟩⟩]
                  let x : BookElectionCourse.Version := (BookQueuePeriods.basic,⟨life b,if flag == 1 then 21 else 20,
                    by split <;> decide,h,ns,span w,span u,flag != 0⟩)
                  let data := [code (choices x none),code (choices x (some 2)),code (choices x (some 3)),
                    if compatible (batch x) then 1 else 0]
                  let states := [Policy.byDeadline,.lateAllowed].bind fun r =>
                    (List.range 6).map fun d => showState (state (life b) r d)
                  IO.println (String.intercalate " " ((data ++ states).map toString))
LEAN
"${LAKE:-lake}" env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head -10 "$tmp/out";exit 1; }
python3 - "$tmp/out" <<'PY'
import sys,itertools
rows=iter(open(sys.argv[1]))
count=common=ambiguous=idle=diverge=0
spans=[[0],[1],[0,1]]
for h,b,n,who,u,v,w,flag in itertools.product(range(3),range(5),range(5),range(3),range(3),range(3),range(3),range(3)):
    credit=[None,4,2,5,None][b]
    def winners(i):
        events=[(n,who,False,0,u),(3,1,False,1,v)]
        if b: events.append((b,0,True,1,w))
        if i and flag==2: events.append((i,0,True,0,u))
        rows=[]
        for d,a,act,p,t in events:
            if d<1: continue
            yes=(a==h) if d<=2 else ((not act and a==1) if h==0 else act)
            if yes: rows.append((d,p,spans[t]))
        found=set()
        if rows:
            for clock in itertools.product(*(r[2] for r in rows)):
                key=min((r[0],t) for r,t in zip(rows,clock))
                found.update((d,p) for (d,p,_),t in zip(rows,clock) if (d,t)==key)
        return found
    sets=[winners(i) for i in [None,2,3]]
    ok=bool(set.intersection(*sets))
    expected=[sum(2**(2*d+p) for d,p in s) for s in sets]+[int(ok)]
    def status(late,d):
        if b and b<=d and (late or b<=2): return 3 if credit and credit<=d else 2
        return int(2<d)
    expected.extend(status(late,d) for late in [False,True] for d in range(6))
    actual=list(map(int,next(rows).split()))
    assert actual==expected,(h,b,n,who,u,v,w,flag,actual,expected)
    common+=ok
    ambiguous+=any(len(s)>1 for s in sets)
    idle+=any(not s for s in sets)
    diverge+=expected[4:10]!=expected[10:]
    count+=1
assert count==18225 and next(rows,None) is None
print("electioncourse18225",count,common,ambiguous,idle,diverge)
PY
