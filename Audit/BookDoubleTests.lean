import Audit.BookDoubleSymmetry
namespace Obligations.Audit.BookDouble
open EarnestMoney EarnestMoney.Settlement
open Surety (Moment)
variable {K P : Type}

def half : Measure := .factor ⟨1,2,by decide,by decide⟩
def money := {BookEarnest.price with evidence := {writing := some (⟨1,1⟩,Meaning.earnest)}}
def facts (rate : Measure) (intent : Option Bool) (basis : Option OffsetBasis) : Facts :=
  {otherPerformanceStarted := some false,absenceOfIntent := intent,
   terms := {onGiver := rate,onTaker := rate},provedLoss := 80, offsetBasis := basis}

def read (cause : Cause String) (data : Facts) :=
  (closeContract money ⟨"покупка",⟨2,1⟩,cause⟩ data ⟨3,1⟩).map fun
    | some (.settled a) =>
      some (a.capital.gross,a.retainedAsSanction,a.sanction.gross,a.damages.gross)
    | _ => none

def taker := Cause.nonperformance (some "магазин")
def giver := Cause.nonperformance (some "клиент")

theorem standard :
    let f := facts .ordinary none none
    read .agreement f = .ok (some (50,0,0,.ok 0)) ∧
    read .impossibility416 f = .ok (some (50,0,0,.ok 0)) ∧
    read .delay f = .ok none ∧
    read giver f = .ok (some (0,50,0,.ok 30)) ∧
    read taker f = .ok (some (50,0,50,.ok 30)) ∧
    read taker {f with terms := {losses := .cumulative}} = .ok (some (50,0,50,.ok 80)) := by
  repeat' first | apply And.intro | rfl

theorem reduced :
    read giver (facts half (some true) (some .deposit)) = .ok (some (25,25,0,.ok 30)) ∧
    read taker (facts half (some true) (some .awardedSanction)) = .ok (some (50,0,25,.ok 55)) ∧
    read taker (facts half (some true) none) = .ok (some (50,0,25,.error .offsetBasis)) ∧
    read taker (facts half (some false) none) = .ok (some (50,0,50,.ok 30)) ∧
    read taker (facts half none none) = .error .limitation := by
  repeat' first | apply And.intro | rfl

end Obligations.Audit.BookDouble
