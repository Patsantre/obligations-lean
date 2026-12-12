import Audit.PartialOfferDischarge

namespace Obligations.Audit.SolidaryPartialOffer
open Consistency SeveralDebtors PluralConsistency PersonalDefenceConsistency

/-- Один общий денежный долг, одно предложение по нему, один срез после
зафиксированных событий. У группы один внешний кредитор (none). -/
structure File (n : Nat) extends PartialOfferDischarge.File where
  multiple : 2 ≤ n
  grounds : PluralObligation.Grounds
  payer : Fin n
  paymentDay : Surety.Moment
  affected : Fin n
  personal : PersonalEvent
  facts : Fin n → ClaimFacts
  commonDefence : Prop

private def personalFacts (f : File n) : PersonalDefenceConsistency.History (Option (Fin n)) Nat :=
  ⟨none,fun _ => .perform f.event.balance,
    fun i => match i with | some j => f.facts j | none => ⟨False,False,False⟩,
    some f.affected,f.personal⟩

def pluralFacts (f : File n) : PluralConsistency.History n :=
  ⟨f.multiple,f.offer.due,f.grounds,
    match f.event with
    | .proposed => []
    | .credited _ => [(f.paymentDay,.satisfied f.payer f.offer.offered)],
    record f.facts f.affected f.personal,f.commonDefence⟩

def query (i : Fin n) (balance : Nat) : Claim (Option (Fin n)) Nat :=
  ⟨none,some i,.perform balance⟩

structure Outcome (n : Nat) where
  status : PartialPerformanceConsistency.Outcome
  balance : Nat
  passes : Fin n → Nat → Prop
  personal : Claim (Option (Fin n)) Nat → Prop

inductive Topic where | personalBasis | relativity | enrichment | partialTender | plurality |
  solidarity | defences | discharge

def paragraph : Topic → Paragraphs.Paragraph
  | .personalBasis => ⟨.notion,0⟩
  | .relativity => ⟨.notion,2⟩
  | .enrichment => ⟨.notion,1⟩
  | .partialTender => ⟨.performance,4⟩
  | .plurality => ⟨.performance,18⟩
  | .solidarity => ⟨.performance,19⟩
  | .defences => ⟨.performance,20⟩
  | .discharge => ⟨.termination,1⟩

def part : Topic → Family.Part (File n) Unit (Outcome n)
  | .personalBasis | .relativity => Family.part (PersonalDefenceConsistency.model (Option (Fin n)) Nat)
      ⟨personalFacts,id⟩ Outcome.personal
  | .plurality | .solidarity | .defences => Family.part solidary ⟨pluralFacts,id⟩
      (fun o => ⟨o.balance,o.passes⟩)
  | .enrichment | .partialTender => Family.part PartialPerformanceConsistency.partialOffer
      ⟨fun f => f.toHistory,id⟩ Outcome.status
  | .discharge => Family.part PaymentDischargeConsistency.settlement
      ⟨fun f => PartialOfferDischarge.posting f.toFile,id⟩ (fun o => PartialOfferDischarge.book o.balance)

theorem registered (i : Topic) : Paragraphs.Specializes (part (n := n) i).localModel
    (Paragraphs.entry (paragraph i)).statement := by
  cases i <;> repeat first | exact .direct | apply Paragraphs.Specializes.typeArg | apply Paragraphs.Specializes.arg

def valid (a : Assessment (File n) Unit) :=
  a.knownThrough.before a.cut = false ∧ a.cut.before a.history.paymentDay = false ∧ applicable a.history.grounds

/-- Сверка суммы и личных препятствий по каждому ответчику. Допускается
требование части остатка, а общие возражения проверяются отдельно. -/
def agrees (a : Assessment (File n) Unit) (o : Outcome n) :=
  o.balance = a.history.event.balance ∧ ∀ i amount, o.passes i amount ↔
    0 < amount ∧ amount ≤ o.balance ∧ ¬ a.history.commonDefence ∧ o.personal (query i o.balance)

def model {n : Nat} := Family.model (part (n := n)) valid agrees

private theorem balance_eq (f : File n) (cut : Surety.Moment) (visible : cut.before f.paymentDay = false) :
    (ledger (pluralFacts f) cut).remaining = f.event.balance := by
  rw [ledger_remaining]
  cases ev : f.event <;> simp [eventsAt,pluralFacts,ev,visible,cash,Money.PaymentEvent.balance]

theorem jointly_realizable : JointlyRealizable (model (n := n)) := by
  intro a ok
  obtain ⟨clock,visible,solid⟩ := ok
  let f := a.history
  let pa : Assessment (PartialOfferDischarge.File) Unit := ⟨f.toFile,a.cut,a.knownThrough,()⟩
  obtain ⟨⟨status,amount⟩,payment⟩ := PartialOfferDischarge.jointly_realizable pa clock
  have amountEq := ((PartialOfferDischarge.witness_exact pa clock ..).mp payment).2
  obtain ⟨_,payParts⟩ := (Family.witness_iff ..).mp payment
  let ca : Assessment (PluralConsistency.History n) Unit := ⟨pluralFacts f,a.cut,a.knownThrough,()⟩
  let da : Assessment (PersonalDefenceConsistency.History (Option (Fin n)) Nat) Unit :=
    ⟨personalFacts f,a.cut,a.knownThrough,()⟩
  obtain ⟨book,wb⟩ := solidary_realizable ca ⟨clock,solid⟩
  obtain ⟨claims,wc⟩ := personalDefence_realizable _ _ da clock
  have balance : book.balance = f.event.balance :=
    (wb.1.2.1.trans (ledger_remaining ..).symm).trans (balance_eq f a.cut visible)
  have link (i : Fin n) : claims (query i book.balance) ↔
      (record f.facts f.affected f.personal i).PassesTwoChecks := by
    have h := wc.1 (query i book.balance)
    change _ ↔ (none = none ∧ some i = some i ∧ Content.perform book.balance = .perform f.event.balance) ∧ _ at h
    by_cases same : i = f.affected <;> simpa [query,da,personalFacts,balance,record,same] using h
  refine ⟨⟨status,book.balance,book.passes,claims⟩,(Family.witness_iff ..).mpr ⟨⟨balance,?_⟩,?_⟩⟩
  · intro i amount
    dsimp only
    rw [link]
    exact wb.1.2.2 i amount
  · intro i _
    cases i with
    | personalBasis | relativity => exact wc
    | plurality | solidarity | defences => exact wb
    | enrichment | partialTender => exact payParts .partialOfferRule trivial
    | discharge =>
      have same : book.balance = amount := balance.trans amountEq.symm
      change Composition.Witness PaymentDischargeConsistency.settlement _ (PartialOfferDischarge.book book.balance)
      rw [same]
      exact payParts .discharge trivial

theorem claim_exact (a : Assessment (File n) Unit) (w : Composition.Witness model a o)
    (i : Fin n) (amount : Nat) :
    o.passes i amount ↔ 0 < amount ∧ amount ≤ a.history.event.balance ∧
      ¬ a.history.commonDefence ∧ (record a.history.facts a.history.affected a.history.personal i).PassesTwoChecks := by
  obtain ⟨link,all⟩ := (Family.witness_iff ..).mp w
  have law := (all .solidarity trivial).1.2.2 i amount
  change o.passes i amount ↔ 0 < amount ∧ amount ≤ o.balance ∧ _ at law
  rw [link.1] at law
  exact law

private def sample (paid : Bool) : Assessment (File 2) Unit :=
  let tender : PartialPerformanceConsistency.History := ⟨⟨False,False,fun _ _ => False⟩,⟨100,40⟩⟩
  let f : PartialOfferDischarge.File := ⟨tender,if paid then .credited (by decide : 40 ≤ 100) else .proposed⟩
  ⟨⟨f,by decide,{solidarityByLawOrContract := true},1,⟨1,0⟩,0,.limitationPleaded,
    fun _ => ⟨True,True,False⟩,False⟩,⟨1,0⟩,⟨1,0⟩,()⟩

private theorem sample_valid (paid : Bool) : valid (sample paid) :=
  ⟨rfl,rfl,Or.inl rfl⟩

example : ∃ o, Composition.Witness model (sample true) o ∧ o.balance = 60 ∧
    ¬ o.passes 0 60 ∧ o.passes 1 60 ∧ ¬ o.passes 1 61 := by
  obtain ⟨o,w⟩ := jointly_realizable _ (sample_valid true)
  refine ⟨o,w,((Family.witness_iff ..).mp w).1.1,?_,?_,?_⟩
  · intro h
    exact ((claim_exact _ w 0 60).mp h).2.2.2.2 ⟨trivial,trivial⟩
  · exact (claim_exact _ w 1 60).mpr ⟨by decide,by decide,id,trivial,fun h => h.2⟩
  · intro h
    exact (by decide : ¬61 ≤ 60) ((claim_exact _ w 1 61).mp h).2.1

example : ∃ o, Composition.Witness model (sample false) o ∧ o.balance = 100 ∧ o.passes 1 100 := by
  obtain ⟨o,w⟩ := jointly_realizable _ (sample_valid false)
  exact ⟨o,w,((Family.witness_iff ..).mp w).1.1,
    (claim_exact _ w 1 100).mpr ⟨by decide,by decide,id,trivial,fun h => h.2⟩⟩

end Obligations.Audit.SolidaryPartialOffer
