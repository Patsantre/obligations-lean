import Audit.BookRestoredInterval
namespace Obligations.Audit.BookSpread
open Damages Damages.Cover
open CoverDamageExamples (endWork)
open Surety (Moment)

def deal (side : Side) (price : Nat) : Deal String String :=
  let who := endWork.ref.creditor
  ⟨endWork.ref,"A",if side == .buy then who else "X",if side == .sell then who else "X",
    ⟨25,0⟩,⟨25,0⟩,.decided true ⟨25,0⟩,.decided true ⟨25,0⟩,"U","R",1,price⟩

def spread (side : Side) (base actual spot : Nat) :=
  let t := Moment.mk 26 0
  let prices : Prices String String :=
    {completeThrough := t,deals := [deal side actual],
     spots := [⟨"U","P","R",endWork.effective,t,spot⟩]}
  (difference ⟨endWork.ref,.episode .liable⟩ endWork ⟨"U","P","R",2,base,side⟩
    prices (.deals true) t t).map Result.difference

set_option maxRecDepth 8192
set_option maxHeartbeats 600000
theorem formula (side : Side) (b a s : Nat) :
    spread side b a s = .ok (if side == .buy then a+s-2*b else 2*b-(a+s)) := by
  cases side
  · change Except.ok (0+1*a+1*s+1*0-2*b) = (Except.ok (a+s-2*b) : Except (Issue String) Nat)
    simp
  change Except.ok (2*b+1*0-(0+1*a+1*s)) = (Except.ok (2*b-(a+s)) : Except (Issue String) Nat)
  simp

end Obligations.Audit.BookSpread
