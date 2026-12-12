import Audit.ThirdPartyBook

/- Проверка прочих условий предложения отделена от последствий
фактического платежа. Личная защита касается требования плательщика. -/
namespace Obligations.Audit.ThirdPartyClaims
open Consistency RecipientPayment ThirdPartyPayment PaymentAllocation ThirdPartyReceipt
open ProperPerformanceConsistency SeveralDebtors
variable {K P I Q R : Type} {s : Sales K P I} {t : Tender s}
variable [DecidableEq K] [DecidableEq P]

structure History (t : Tender s) (Q R : Type) extends File t where
  standards : ProperPerformance.Standards Q R AmountOnDay
  facts : ClaimFacts
  event : PersonalEvent

variable (f : History t Q R)

def amount (v : File t) := ThirdPartyConsistency.acquired v.basis (initial v).principal
  (posted v).remaining.principal

def personal : PersonalDefenceConsistency.History P (SaleAct I) :=
  ⟨f.payment.payer,fun _ => .perform (SaleAct.fromKopecks (amount f.toFile)),
    fun p => if p = s.buyer then f.facts else ⟨False,False,False⟩,s.buyer,f.event⟩

def assess : ProperPerformanceConsistency.History Q R AmountOnDay :=
  ⟨f.standards,f.payment.file.handover.cash⟩

abbrev Query (P I : Type) := PersonalDefenceConsistency.Claim P (SaleAct I)
structure Outcome (P I : Type) where
  money : ThirdPartyBook.Outcome P I
  verdict : Verdict
  defence : Query P I → Prop

inductive Topic where | paid (i : ThirdPartyBook.Topic) | standards | claim | relativity

def paragraph : Topic → Paragraphs.Paragraph
  | .paid i => ThirdPartyBook.paragraph i
  | .standards => ⟨.performance,0⟩
  | .claim => ⟨.notion,0⟩
  | .relativity => ⟨.notion,2⟩

def payment : Projection (History t Q R) Unit (File t) Unit := ⟨History.toFile,id⟩

def part : Topic → Family.Part (History t Q R) Unit (Outcome P I)
  | .paid i =>
    let p := ThirdPartyBook.part (t := t) i
    ⟨_,_,_,_,_,_,p.localModel,⟨fun h => p.inputs.facts h.toFile,p.inputs.reading⟩,
      fun o => p.outcome o.money,fun a => p.applies (payment a)⟩
  | .standards => Family.part performance ⟨assess,id⟩ Outcome.verdict
  | .claim | .relativity =>
    {Family.part (PersonalDefenceConsistency.model P (SaleAct I)) ⟨personal,id⟩ Outcome.defence with
      applies := fun a => amount a.history.toFile ≠ 0}

theorem registered (i : Topic) : Paragraphs.Specializes (part (t := t) (Q := Q) (R := R) i).localModel
    (Paragraphs.entry (paragraph i)).statement := by
  cases i with
  | paid j => exact ThirdPartyBook.registered j
  | _ => repeat first | exact .direct | apply Paragraphs.Specializes.typeArg | apply Paragraphs.Specializes.arg

def valid (a : Assessment (History t Q R) Unit) := ThirdPartyBook.valid (payment a) ∧
  a.history.payment.file.handover.cash.day ≤ a.cut.day

def verdictFor (v : Verdict) (h : ProperPerformanceConsistency.History Q R AmountOnDay) :=
  (v = .proper ↔ Covered h.standards ∧ h.standards.Proper h.tender) ∧
  (v = .improper ↔ ¬ h.standards.Proper h.tender) ∧
  (v = .undetermined ↔ ¬Covered h.standards ∧ h.standards.Proper h.tender)

theorem classify (a : Assessment (ProperPerformanceConsistency.History Q R AmountOnDay) Unit)
    (v : Verdict) (w : Composition.Witness performance a v) : verdictFor v a.history := by
  have pos := w.1
  cases v <;> simp only [performance,meetsSources_iff] at pos <;>
    simp [verdictFor] <;> simp_all

def linked (a : Assessment (History t Q R) Unit) (o : Outcome P I) :=
  let v := a.history
  let amt := o.money.third.acquiredPrincipal
  ThirdPartyBook.linked (payment a) o.money ∧ verdictFor o.verdict (assess v) ∧
    amt = amount v.toFile ∧
    o.money.third.payerPosition = ThirdPartyConsistency.payerClaim v.payment amt ∧
    ∀ q : Query P I, o.defence q ↔ amt ≠ 0 ∧ q.claimant = v.payment.payer ∧
      q.respondent = s.buyer ∧ q.requested = .perform (SaleAct.fromKopecks amt) ∧
      (v.event.apply v.facts).PassesTwoChecks

def model := Family.model (part (t := t) (Q := Q) (R := R)) valid linked

theorem defence_exact (a : Assessment (History t Q R) Unit)
    (x : Query P I → Prop) (w : Composition.Witness (PersonalDefenceConsistency.model P (SaleAct I))
      ⟨personal a.history,a.cut,a.knownThrough,()⟩ x) (q : Query P I) :
    x q ↔ q.claimant = a.history.payment.payer ∧ q.respondent = s.buyer ∧
      q.requested = .perform (SaleAct.fromKopecks (amount a.history.toFile)) ∧
      (a.history.event.apply a.history.facts).PassesTwoChecks := by
  have h := w.1 q
  change x q ↔ (q.claimant = a.history.payment.payer ∧ q.respondent = q.respondent ∧
    q.requested = .perform (SaleAct.fromKopecks (amount a.history.toFile))) ∧
    (record (personal a.history).facts s.buyer a.history.event q.respondent).PassesTwoChecks at h
  by_cases e : q.respondent = s.buyer
  · simpa [record,personal,e,and_assoc] using h
  · simpa [record,personal,e,ClaimFacts.PassesTwoChecks] using h

theorem jointly_realizable : JointlyRealizable (model (t := t) (Q := Q) (R := R)) := by
  intro a ok
  have clock : a.knownThrough.before a.cut = false := ok.1.1
  obtain ⟨money,w⟩ := ThirdPartyBook.jointly_realizable (payment a) ok.1
  obtain ⟨agree,parts⟩ := (Family.witness_iff ..).mp w
  obtain ⟨v,verdict⟩ := performance_realizable ⟨assess a.history,a.cut,a.knownThrough,()⟩ clock
  obtain ⟨x,claim⟩ := PersonalDefenceConsistency.personalDefence_realizable P (SaleAct I)
    ⟨personal a.history,a.cut,a.knownThrough,()⟩ clock
  have eq : money.third.acquiredPrincipal = amount a.history.toFile := by
    have e := agree.2.2.2.2.2.2.2
    rw [agree.2.1] at e
    exact e
  have payer : money.third.payerPosition = ThirdPartyConsistency.payerClaim
      a.history.payment money.third.acquiredPrincipal := (parts .payer trivial).1.1
  let answer := fun q => amount a.history.toFile ≠ 0 ∧ x q
  refine ⟨⟨money,v,answer⟩,(Family.witness_iff ..).mpr ⟨?_,?_⟩⟩
  · refine ⟨agree,classify _ _ verdict,eq,payer,?_⟩
    intro q
    dsimp only [answer]
    rw [eq,defence_exact a x claim q]
  · intro i active
    cases i with
    | paid j => exact parts j active
    | standards => exact verdict
    | claim | relativity =>
      have nonzero : amount a.history.toFile ≠ 0 := active
      have same : answer = x := funext fun q => propext ⟨And.right,fun h => ⟨nonzero,h⟩⟩
      change Composition.Witness _ _ answer
      rw [same]
      exact claim

/-- Можно ли подтвердить отметку о прочих условиях предложения?
При пробеле и отсутствии нарушения требуется дополнительная информация. -/
def confirm : Verdict → Bool → Option Bool
  | .proper,b => some b
  | .improper,b => some (!b)
  | .undetermined,_ => none

def checkedFlag (o : Outcome P I) := confirm o.verdict f.payment.offer.otherwiseProper

theorem flag_exact (a : Assessment (History t Q R) Unit) (o : Outcome P I)
    (w : Composition.Witness model a o) :
    let h := assess a.history
    let flag := a.history.payment.offer.otherwiseProper
    (checkedFlag a.history o = some true ↔
      (flag = true ∧ Covered h.standards ∧ h.standards.Proper h.tender) ∨
      (flag = false ∧ ¬h.standards.Proper h.tender)) ∧
    (checkedFlag a.history o = none ↔ ¬Covered h.standards ∧ h.standards.Proper h.tender) := by
  obtain ⟨p,i,u⟩ := ((Family.witness_iff ..).mp w).1.2.1
  dsimp only at p i u ⊢
  rw [← p,← i,← u]
  cases e : o.verdict <;> cases b : a.history.payment.offer.otherwiseProper <;>
    simp [checkedFlag,confirm,e,b]

theorem confirmed_iff (a : Assessment (History t Q R) Unit) (ok : valid a) :
    (∃ o, Composition.Witness model a o ∧ checkedFlag a.history o = some true) ↔
      let h := assess a.history
      let flag := a.history.payment.offer.otherwiseProper
      (flag = true ∧ Covered h.standards ∧ h.standards.Proper h.tender) ∨
      (flag = false ∧ ¬h.standards.Proper h.tender) := by
  constructor
  · rintro ⟨o,w,h⟩
    exact (flag_exact a o w).1.mp h
  · intro h
    obtain ⟨o,w⟩ := jointly_realizable a ok
    exact ⟨o,w,(flag_exact a o w).1.mpr h⟩

end Obligations.Audit.ThirdPartyClaims
