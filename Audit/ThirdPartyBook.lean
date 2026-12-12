import Audit.ThirdPartyReceipt

namespace Obligations.Audit.ThirdPartyBook
open Consistency RecipientPayment ThirdPartyPayment DesignatedPayment PaymentAllocation PaymentComponents
open PaymentDischargeConsistency ThirdPartyReceipt
variable {K P I : Type} {s : Sales K P I} {t : Tender s}
variable [DecidableEq K] [DecidableEq P]

structure Outcome (P I : Type) where
  received : RecipientConsistency.Outcome
  third : ThirdPartyConsistency.Outcome P I
  shares : Amounts
  accounts : Account → Nat

inductive Topic where | recipient | payer | designation | discharge | funding

def paragraph : Topic → Paragraphs.Paragraph
  | .recipient => ⟨.performance,5⟩
  | .payer => ⟨.performance,6⟩
  | .designation => ⟨.performance,14⟩
  | .discharge => ⟨.termination,1⟩
  | .funding => ⟨.succession,5⟩

def book : Projection (File t) Unit PaymentConsistency.History Unit := ⟨allocation,id⟩

def part : Topic → Family.Part (File t) Unit (Outcome P I)
  | .recipient => Family.part RecipientConsistency.recipient ⟨recipient,id⟩ Outcome.received
  | .payer => Family.part ThirdPartyConsistency.paymentModel ⟨File.toHistory,id⟩ Outcome.third
  | .designation => Family.part PaymentConsistency.distribution
      ⟨fun f => forDistribution.facts (allocation f),id⟩ Outcome.shares
  | .discharge => Family.part settlement book Outcome.accounts
  | .funding =>
    {Family.part (StatutoryFundingConsistency.model (K := K) (P := P) (I := Unit))
      ⟨funding,id⟩ (fun o => .ok (o.third.acquiredPrincipal,o.received.designated.principal)) with
      applies := fun a => activates a.history}

theorem registered (i : Topic) : Paragraphs.Specializes (part (t := t) i).localModel
    (Paragraphs.entry (paragraph i)).statement := by
  cases i <;> repeat first | exact .direct | apply Paragraphs.Specializes.typeArg | apply Paragraphs.Specializes.arg

def valid (a : Assessment (File t) Unit) :=
  a.knownThrough.before a.cut = false ∧ a.history.day = a.cut.day ∧
  a.history.payment.internalBasis = a.history.basis.internal

def linked (a : Assessment (File t) Unit) (o : Outcome P I) :=
  let f := a.history
  o.received.credited = gross f ∧ o.received.designated = (posted f).remaining ∧
  o.third.sellerPrincipal = o.received.designated.principal ∧
  o.accounts (.debt .first) = o.received.designated.total ∧
  o.accounts (.debt .second) = o.received.otherDebt.total ∧
  o.accounts .unapplied = o.received.excess ∧
  o.shares.total + o.received.excess = o.received.credited ∧
  o.third.acquiredPrincipal = ThirdPartyConsistency.acquired f.basis (initial f).principal
    o.received.designated.principal

def model := Family.model (part (t := t)) valid linked

theorem jointly_realizable : JointlyRealizable (model (t := t)) := by
  intro a ok
  obtain ⟨clock,day,basis⟩ := ok
  let f := a.history
  obtain ⟨r,wr⟩ := RecipientConsistency.recipient_realizable
    ⟨recipient f,a.cut,a.knownThrough,()⟩ clock
  obtain ⟨p,wp⟩ := ThirdPartyConsistency.payment_realizable
    ⟨f.toHistory,a.cut,a.knownThrough,()⟩ ⟨clock,basis⟩
  obtain ⟨credit,designated,otherDebt,excess⟩ := recipient_exact a day r wr
  have seller := third_exact a day p wp
  have transfer : p.acquiredPrincipal = ThirdPartyConsistency.acquired f.basis
      (initial f).principal p.sellerPrincipal := wp.1.2.2.1
  have ready : settlement.admissible (book a) := by
    refine ⟨clock,?_,Nat.min_le_right _ _⟩
    change min (gross f) (initial f).total ≤ (initial f).total + (otherOpening f).total
    omega
  obtain ⟨⟨shares,out⟩,pair,link⟩ := combined_covers_payment _ ready
  obtain ⟨allocated,discharged,_⟩ := (Composition.witness_iff ..).mp pair
  have used : shares.total = min (gross f) (initial f).total := allocated.1.2.2.1
  have unused : shares.second = 0 := allocated.1.2.2.2
  have first : out (.debt .first) + shares.first = (initial f).total := link.1 .first
  have second : out (.debt .second) + shares.second = (otherOpening f).total := link.1 .second
  have cash : out .unapplied + shares.total = gross f := link.2
  have l : (posted f).unapplied = gross f - (initial f).total := (lastInLine ..).2
  have c : (posted f).remaining.total + gross f = (initial f).total + (posted f).unapplied :=
    settlementConserves ..
  refine ⟨⟨r,p,shares,out⟩,(Family.witness_iff ..).mpr ⟨?_,?_⟩⟩
  · have eq := seller.trans (congrArg Debt.principal designated.symm)
    refine ⟨credit,designated,eq,?_,?_,?_,?_,?_⟩
    all_goals dsimp only
    · rw [designated]
      simp only [Amounts.total] at used
      change out (.debt .first) = (posted f).remaining.total
      omega
    · rw [otherDebt]
      exact (by simpa [unused] using second)
    · rw [excess]; change out .unapplied = (posted f).unapplied; omega
    · rw [credit,excess]; change shares.total + (posted f).unapplied = gross f; omega
    · rw [← eq]; exact transfer
  · intro i active
    cases i with
    | recipient => exact wr
    | payer => exact wp
    | designation => exact allocated
    | discharge => exact discharged
    | funding =>
      have on : activates f := active
      have acquired : p.acquiredPrincipal = principalPaid f := by
        rw [transfer,on.1,seller]; rfl
      have w := funded a day active
      rw [← acquired,← designated] at w
      exact w

end Obligations.Audit.ThirdPartyBook
