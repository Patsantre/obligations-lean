#!/usr/bin/env bash
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookClaimReplayTests
open Obligations Obligations.Audit BookClaimSetoff BookOverdue BookClaimReleaseTerms BookClaimReplayNotice
def code : Forgiveness.Status → Nat
  | .presumed => 1
  | .confirmed => 2
  | .objected => 3
  | .ineffective => 4
  | .noOutstanding => 5
  | _ => 0

def main : IO Unit := do
  for k in [1,7,2^70+1] do
    for z in [0,29*k-1,29*k] do
      for s in [Timing.basis,.maturity] do
        for a in [AssignedSetoff.Reading.sarbash2016,.inclusive322,.plenum54] do
          let x := BookClaimBook.file k z s (some false) (some false)
          let .ok l := BookClaimBook.post x a | throw (IO.userError "post")
          for obj in [false,true] do
            for intact in [false,true] do
              let n := notice obj intact
              let .ok first := n.apply l.book (day 20) (day 20) | throw (IO.userError "first")
              let .error (.conflictingEntry _) := (notice (!obj) intact).apply first.book (day 20) (day 23)
                | throw (IO.userError "collision")
              let mut b := first.book
              let mut ds : List (Forgiveness.Document String String) := [.single n]
              for j in [:4] do
                if j > 0 then
                  let add := if j == 1 then
                      {offer false true with
                        id := "last-part",formation := .signed (day 20) yes,
                        coverage := .named [⟨BookClaimBook.main,.part ⟨29*k,30*k⟩,none⟩]}
                    else {offer true false with id := "veto" ++ toString j}
                  let .ok more := add.apply b (day 20) (day 20) | throw (IO.userError s!"doc {j}")
                  b := more.book
                  ds := .single add :: ds
                unless b.releases == ds && b.records == l.book.records do throw (IO.userError "archive")
                let .ok early := b.remaining BookClaimBook.main (day 20) (day 20)
                  | throw (IO.userError "early")
                if obj then
                  let .error (.factNeeded "release-by-notice") := n.apply b (day 20) (day 22)
                    | throw (IO.userError "missing")
                let .ok late := n.apply b (day 20) (day 23) | throw (IO.userError "late")
                let .ok direct := n.apply {l.book with releases := ds} (day 20) (day 23)
                  | throw (IO.userError "direct")
                unless late.status == direct.status && late.effective == direct.effective &&
                    late.book.records == l.book.records && late.book.releases == direct.book.releases &&
                    late.book.releases.length == j+1 && late.book.pacts == direct.book.pacts do
                  throw (IO.userError "diverged")
                let .ok balance := late.book.remaining BookClaimBook.main (day 20) (day 23)
                  | throw (IO.userError "balance")
                IO.println s!"{code first.status} {early} {code late.status} {balance} {late.book.pacts.length}"
LEAN
"${LAKE:-lake}" env lean --run "$tmp/Grid.lean" > "$tmp/out" || { tail "$tmp/out";exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
from pathlib import Path
import sys
rows=iter(Path(sys.argv[1]).read_text().splitlines())
n=restored=0
for k in (1,7,2**70+1):
    for z,s,a,obj,intact,j in product((0,29*k-1,29*k),range(2),range(3),range(2),range(2),range(4)):
        used=k if a==2 or (a==1 and s==0) else 0
        rem=30*k-z-used
        after_part=max(0,rem-(k if j else 0))
        early=0 if intact else after_part
        late=after_part if obj or not intact else 0
        start=4 if not intact else 1 if rem else 5
        end=3 if obj else 4 if not intact else 2 if rem else 5
        pact=int(bool(rem and ((intact and not obj) or j)))
        want=[start,early,end,late,pact]
        got=list(map(int,next(rows).split()))
        assert got==want,(k,z,s,a,obj,intact,j,got,want)
        n+=1
        restored+=late>early
assert n==864 and next(rows,None) is None
print('replay864',n,restored)
PY
