import Audit.CreditMoneyDecision
import Audit.CreditMoneyReplayTests

namespace Obligations.Audit.CreditMoneyVersionTests
open CreditMoneyReplayTests CreditMoneyReplay CreditMoneyVersions CreditMoneyTransitions
open BatchCounterCreditMix (final connected)
open BatchCounterExample (loan rent)
open BatchCounterLater (vs v)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def lease (_ : Unit) := rent.target
def earlier : Version lease := ⟨BatchCounterCreditMix.book,⟨⟨8,0⟩,[],
  BatchCounterCredit.accounting _ _ [] (by intro k d c _ _ p m; contradiction),
  fun _ => ⟨rent.target,_,_,500,0,rfl,rfl,rfl,rfl⟩,fun _ => rfl⟩⟩
def later : Version lease := ⟨final,⟨⟨9,0⟩,vs,(connected 9).1,
  fun _ => ⟨rent.target,_,_,350,0,rfl,rfl,rfl,rfl⟩,fun _ => rfl⟩⟩

theorem posted : change earlier later () = ⟨0,0,0,150,0⟩ := by rfl

def first : Version keys := ⟨final,⟨⟨8,0⟩,[v],(connected 8).1,
  fun _ => ⟨loan.target,_,_,375,0,rfl,rfl,rfl,rfl⟩,fun _ => rfl⟩⟩
def second : Version keys := ⟨final,day9⟩

def event := {BatchCounterCreditMix.prior with id := "условие-2",extent := .part ⟨150,450⟩, when := ⟨9,1⟩, happened := .decided true ⟨9,1⟩}
def revised := {final with records := event :: final.records}
def third : Version keys := ⟨revised,⟨⟨9,1⟩,[],
  BatchCounterCredit.accounting _ _ [] (by intro k d c _ _ p m; contradiction),
  fun _ => ⟨loan.target,_,_,50,0,rfl,rfl,rfl,rfl⟩,fun _ => rfl⟩⟩

theorem reduction : change second third () = ⟨0,0,0,0,300⟩ := by rfl

def retracted := {final with records := {event with happened := .decided false ⟨10,0⟩} :: final.records}
def fourth : Version keys := ⟨retracted,⟨⟨10,0⟩,[],
  BatchCounterCredit.accounting _ _ [] (by intro k d c _ _ p m; contradiction),
  fun _ => ⟨loan.target,_,_,350,0,rfl,rfl,rfl,rfl⟩,fun _ => rfl⟩⟩

theorem restored : change third fourth () = ⟨0,300,0,0,0⟩ := by rfl

def raised : Discharge.Book String String :=
  let loanPlan : Security.Installments String String :=
    ⟨"возврат","К","Д",1,600,[⟨7,600⟩],by decide,[]⟩
  let duty : Discharge.Duty String String :=
    ⟨{schedule := Delay.Schedule.ofInstallments "заём" "просрочка" loanPlan 8 ⟨10,0⟩},true⟩
  {final with duties := [duty]}
def larger : Version keys := ⟨raised,⟨⟨10,0⟩,[],
  BatchCounterCredit.accounting _ _ [] (by intro k d c _ _ p m; contradiction),
  fun _ => ⟨loan.target,_,_,450,0,rfl,rfl,rfl,rfl⟩,fun _ => rfl⟩⟩

theorem extension : change second larger () = ⟨100,0,0,0,0⟩ := by rfl

open CreditMoneyDifference

theorem conflict : ¬ ∃ v, joint .whole first (due first.frame) [second,third,fourth] v := by
  rw [whole]
  intro h
  have le : 75 ≤ 50 := h.2.2.1 ()
  exact (by decide : ¬ 75 ≤ 50) le

theorem recordedHistory : joint .designated first (due first.frame) [second,third,fourth]
    [fun _ => ⟨25,350,75⟩,fun _ => ⟨0,50,0⟩,fun _ => ⟨0,350,0⟩] :=
  designated first [second,third,fourth] ⟨rfl,rfl,rfl,trivial⟩

theorem increased : ∃ v, joint .whole first (due first.frame) [second,larger] v := by
  rw [whole]
  exact ⟨⟨rfl,rfl,trivial⟩,fun _ => Nat.zero_le _,fun _ => show 75 ≤ 450 by decide,trivial⟩

theorem diagnostic :
    CreditMoneyDecision.check [()] first (fun _ => 0) [second,third,fourth] =
      some (.shortage ⟨9,1⟩ () 75 50) ∧
    CreditMoneyDecision.check [()] first (fun _ => 0) [second,larger] = none ∧
    CreditMoneyDecision.check [()] first (fun _ => 0) [second,second] =
      some (.dates ⟨9,0⟩ ⟨9,0⟩) := ⟨rfl,rfl,rfl⟩

end Obligations.Audit.CreditMoneyVersionTests
