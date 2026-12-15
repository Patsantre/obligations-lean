import Audit.CreditMoneyConsensus
import Audit.CreditMoneyTests

namespace Obligations.Audit.CreditMoneyReplayTests
open CreditMoneyRegistry CreditMoneyReadings CreditMoneyHistory CreditMoneySeries CreditMoneyReplay
open BatchCounterExample (loan)
open BatchCounterLater (vs)
open BatchCounterCreditMix (final connected)
open CreditOperationTests (mixed)
set_option maxHeartbeats 900000
set_option maxRecDepth 8192

def keys (_ : Unit) := loan.target

def day9 : Frame final keys :=
  ⟨⟨9,0⟩,vs,(connected 9).1,fun _ =>
    ⟨loan.target,_,_,350,75,rfl,mixed.1,rfl,mixed.2⟩,fun _ => rfl⟩

def day10 : Frame final keys :=
  ⟨⟨10,0⟩,vs,(connected 10).1,fun _ =>
    ⟨loan.target,_,_,350,0,rfl,rfl,rfl,rfl⟩,fun _ => rfl⟩

def days := [day9,day10]
def start : Balance Unit := fun _ => 375

theorem ok : continuous ⟨8,0⟩ start days := ⟨rfl,rfl,rfl,rfl,trivial⟩

def units : List (Report Unit) := [fun _ => ⟨25,350,75⟩,fun _ => ⟨0,350,0⟩]
def money : List (Report Unit) := [fun _ => ⟨100,275,0⟩,fun _ => ⟨0,275,0⟩]

theorem alternatives (v : List (Report Unit)) :
    (∃ s, realizes s start (days.map step) v) ↔ v = units ∨ v = money :=
  singleReading _ _ _ ok v

def reset : List (Report Unit) := [fun _ => ⟨100,275,0⟩,fun _ => ⟨0,350,0⟩]

theorem daily :
    supports (file final ⟨9,0⟩ vs) ⟨9,0⟩ .whole (shifted final ⟨9,0⟩ vs) ∧
    supports (file final ⟨10,0⟩ vs) ⟨10,0⟩ .whole (shifted final ⟨10,0⟩ vs) ∧
    reset = [fun i => shifted final day9.time vs (day9.rows i),
             fun i => shifted final day10.time vs (day10.rows i)] :=
  ⟨(both _ _ _ day9.law).2,(both _ _ _ day10.law).2,rfl⟩

theorem rejected : ¬ ∃ s, realizes s start (days.map step) reset := by
  rw [alternatives]
  rintro (e|e)
  · have h : (100 : Nat) = 25 := congrArg (fun f => (f ()).credited) (List.cons.inj e).1
    contradiction
  have h : (350 : Nat) = 275 :=
    congrArg (fun f => (f ()).due) (List.cons.inj (List.cons.inj e).2).1
  contradiction

theorem isolatedCuts :
    bookAnswer (file final day9.time vs (day9.rows ())) = none ∧
    bookAnswer (file final day10.time vs (day10.rows ())) = some ⟨0,350,0⟩ :=
  ⟨rfl,rfl⟩

theorem carriedGap : CreditMoneyConsensus.common start (days.map step) () = none := by
  rw [CreditMoneyConsensus.fromBook _ _ _ ok]
  exact ⟨show 0 < 350 by decide,show 0 < 75 by decide⟩

end Obligations.Audit.CreditMoneyReplayTests
