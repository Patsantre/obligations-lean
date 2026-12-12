import Audit.CapitalClosing
import Audit.CapitalLedgerTests

namespace Obligations.Audit.CapitalDecisionTests
open IndependentGuarantee Variation CapitalDecision CapitalClosing CapitalLedger
open CapitalLedgerTests PacketCoverTests ReturnRegister

theorem prepared_order (p : RecoveryPlan String String)
    (h : two.prepareRecovery mandateTwo seen false = .ok p) :
    CapitalPreparation.times p.payments = [⟨24,7⟩,⟨24,6⟩] ∧
    CapitalSweep.Newest (candidate p).result.outlays.reverse := by
  refine ⟨?_,ready _ _ _ _ _ h⟩
  have eq := (run two mandateTwo seen false p h).symm.trans computed
  split at eq
  · have e := Except.ok.inj eq
    have same := congrArg RecoveryTrace.payments e
    change p.payments.reverse = tr.payments at same
    have q := congrArg List.reverse same
    rw [List.reverse_reverse] at q
    rw [q]
    rfl
  contradiction

def over := {mandateTwo with
  credits := some
    [("В1",⟨cut,.principal,none,50001⟩),("В2",⟨last,.surety,some "Т",50000⟩)]}

def unposted := (two.prepareRecovery over seen false).toOption.get (by rfl)

theorem failed_after_sort :
    CapitalSweep.Newest (candidate unposted).result.outlays.reverse ∧
    ¬ ∃ ps, Legal (candidate unposted).result.outlays unposted.credits ps := by
  have h : two.prepareRecovery over seen false = .ok unposted := by rfl
  exact ⟨ready _ _ _ _ _ h,(rejected _ _ _ _ _ h).mp (by rfl)⟩

def late := {mandateTwo with
  credits := some
    [("В2",⟨last,.surety,some "Т",50000⟩),("В1",⟨cut,.principal,none,50000⟩),
     ("В3",⟨⟨26,1⟩,.principal,none,1⟩)]}

example : two.recoveryTrace late seen false = .ok tr := by rfl
example : two.recoveryTrace late ⟨26,1⟩ false = .error .repaymentAllocation := by rfl

def extra := {mandateTwo with cover := {
  settlements := [("П",⟨"банк",⟨"Г","Т","покупатель","RUB",⟨25,3⟩,25,some true⟩⟩)]
  consents := [⟨"Г","банк","поставщик","П",⟨25,4⟩,15⟩]
  refunds := [("В3",⟨"П",⟨25,5⟩,5⟩)]}}

def fullTrace := {tr with liability := ⟨25,15,5,10⟩}

theorem separate :
    two.recoveryTrace extra seen false = .ok tr ∧
    two.recoveryTrace extra seen true = .ok fullTrace := by exact ⟨rfl,rfl⟩

theorem balance :
    tr.result.onPrincipal = none ∧
    fullTrace.result.onPrincipal =
      some ⟨"поставщик","банк",.perform ⟨.money "RUB",10⟩⟩ ∧
    ∀ ps, Legal fullTrace.result.outlays fullTrace.credits ps →
      ∀ k, due fullTrace ps seen k = 0 := by
  refine ⟨rfl,rfl,?_⟩
  intro ps h
  exact ((discharged two extra seen false tr separate.1 ps h).mp rfl).1

def collision := {extra with cover := {extra.cover with refunds := [("В2",⟨"П",⟨25,5⟩,5⟩)]}}

example (own : Bool) : two.prepareRecovery collision seen own = .error .repaymentRecord ∧
    two.recoveryTrace collision seen own = .error .repaymentRecord := by
  cases own <;> exact ⟨rfl,rfl⟩

open ReturnCapacity

def one := {mandateTwo with credits := some [("В1",⟨cut,.principal,none,50000⟩)]}
def partialTrace := {tr with returned := 50000,credits := [⟨cut,.principal,none,50000⟩]}

theorem calculated : two.recoveryTrace one seen false = .ok partialTrace := by rfl

def pick (k : String) : List (Posting String) :=
  [⟨⟨cut,.principal,none,50000⟩,fun i => if i = k then 50000 else 0⟩]

theorem allowed (k : String) (key : k = "Т" ∨ k = "Б") :
    Legal partialTrace.result.outlays partialTrace.credits (pick k) := by
  change Legal tr.result.outlays [⟨cut,.principal,none,50000⟩] (pick k)
  rw [rows]
  refine ⟨⟨rfl,?_⟩,?_⟩
  · intro p m
    simp [pick] at m
    subst p
    constructor
    · rcases key with rfl | rfl <;> rfl
    · intro i miss
      change (if i = k then 50000 else 0) = 0
      split
      · subst i
        rcases key with rfl | rfl <;> exact False.elim (miss (by decide))
      rfl
  · intro t i
    by_cases ne : i = k
    · subst i
      cases h : t.before cut with
      | true => simp [direct,tally,used,pick,h]
      | false =>
        have a : t.before ⟨24,6⟩ = false := DatedObservations.le_trans (b := cut) (by decide) h
        have b : t.before ⟨24,7⟩ = false := DatedObservations.le_trans (b := cut) (by decide) h
        rcases key with rfl | rfl <;> simp [direct,gross,tally,used,pick,h,a,b] <;> decide
    simp [direct,tally,used,pick,ne]

theorem different_demands :
    remaining partialTrace (pick "Т") seen = remaining partialTrace (pick "Б") seen ∧
    due partialTrace (pick "Т") seen "Т" = 0 ∧ due partialTrace (pick "Б") seen "Т" = 50000 ∧
    (∃ alloc, Common partialTrace (pick "Т") seen alloc) ∧
    (∃ alloc, Common partialTrace (pick "Б") seen alloc) := by
  have x := allowed "Т" (.inl rfl)
  have y := allowed "Б" (.inr rfl)
  exact ⟨independent _ _ _ _ _ calculated _ _ x y,rfl,rfl,assemble _ _ _ x,assemble _ _ _ y⟩

end Obligations.Audit.CapitalDecisionTests
