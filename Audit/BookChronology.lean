import Audit.BookSourceFiling
import Obligations.SuretyNotice
namespace Obligations.Audit.BookChronology
open Surety Security Consistency Composition SuretyConsistency
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]
variable (f : RecoveryFile Id Party) (cut : Moment) (day : Nat)

abbrev State := MProd Nat (MProd Nat Nat)

def step (suit : Filing Id Party) (r : State) : Except EndIssue (ForInStep State) :=
  let t := f.terms
  let loan := postedInstallments f.loan f.journal
  let paid := totalBy loan.payments day
  let concurrent := r.1
  let lower := r.2.1
  let upper := r.2.2
  if suit.debt != loan.id || suit.undertaking != t.id || suit.claimant != t.creditor ||
      suit.respondent != t.surety || suit.route = .informalDemand || cut.before suit.atTime ||
      suit.atTime.day < t.effectiveFrom || !t.activeOn suit.atTime.day then
    .ok (.yield ⟨concurrent,lower,upper⟩)
  else
    let d := suit.atTime.day
    let prior := loanPosition loan f.status f.calendar (d - 1)
    let claimed := if d = 0 then 0 else min suit.principalClaimed prior.due
    if suit.atTime = cut then .ok (.yield ⟨concurrent + claimed,lower,upper⟩)
    else .ok (.yield ⟨concurrent,max lower (claimed - (paid - totalBy loan.payments (d-1))),upper + claimed⟩)

def scan (xs : List (Filing Id Party)) (r : State) :=
  forIn xs r (step f cut day)

theorem scanned (xs : List (Filing Id Party)) (r : State) (ok : r.2.1 ≤ r.2.2) :
    ∃ t, scan f cut day xs r = .ok t ∧ t.2.1 ≤ t.2.2 := by
  induction xs generalizing r with
  | nil => exact ⟨r,rfl,ok⟩
  | cons x xs ih =>
    have next : ∃ t, step f cut day x r = .ok (.yield t) ∧ t.2.1 ≤ t.2.2 := by
      unfold step
      dsimp only
      split
      · exact ⟨_,rfl,ok⟩
      split
      · exact ⟨_,rfl,ok⟩
      refine ⟨_,rfl,?_⟩
      dsimp only
      omega
    obtain ⟨t,run,good⟩ := next
    unfold scan
    rw [List.forIn_cons,run]
    exact ih t good

variable (xs : List (Filing Id Party)) (amount : Nat)

def resolve : Except EndIssue Nat := do
  let t ← scan f cut day xs ⟨0,0,0⟩
  resolveFiledPrincipal amount t.2.1 t.2.2 t.1

def result (n : Nat) : CreditorClaims Party :=
  ⟨none,Money.paymentDuty f.terms.surety f.terms.creditor id n⟩

theorem actual (d : DemandFacts) (order : Imputation)
    (sel : f.terms.selects f.loan.id f.loan.debtor f.loan.creditor = true)
    (ended : cut.day ≤ day)
    (run : f.collectiblePrincipal day d none order = .ok amount) :
    creditorClaims f day (.debtorLiquidated cut) xs d none order =
      (do let n ← resolve f cut day xs amount; pure (result f n)) := by
  unfold creditorClaims
  simp only [sel,Bool.not_true,Bool.false_eq_true,if_false,run,ended,if_true,
    bind,pure,Except.bind,Except.pure]
  by_cases zero : amount = 0
  · subst amount
    obtain ⟨t,h,_⟩ := scanned f cut day xs ⟨0,0,0⟩ (Nat.le_refl _)
    simp only [resolve,h,bind,Except.bind,if_true]
    rcases t with ⟨a,b,c⟩
    simp [resolveFiledPrincipal,result,Money.paymentDuty]
  rw [if_neg zero]
  rfl

end Obligations.Audit.BookChronology
