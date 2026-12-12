import Audit.PartialOfferSources
import Audit.PaymentDischargeConsistency

namespace Obligations.Audit.PartialOfferDischarge
open Consistency PartialPerformance PartialPerformanceConsistency PaymentDischargeConsistency

/-- Установлено одно денежное требование. Для зачтённого платежа сама
запись содержит доказательство, что сумма не превышает созревший долг. -/
structure File extends History where
  event : Money.PaymentEvent offer

def received (f : File) : Nat := match f.event with
  | .proposed => 0
  | .credited _ => f.offer.offered

def posting (f : File) : PaymentConsistency.History :=
  ⟨⟨f.offer.due,0⟩,received f,.only .first⟩

def book (balance : Nat) : Account → Nat
  | .debt .first => balance
  | .debt .second | .unapplied => 0

def offerInput : Projection File Unit History Unit := ⟨File.toHistory,id⟩
def cashInput : Projection File Unit PaymentConsistency.History Unit := ⟨posting,id⟩

inductive Topic where | enrichment | partialOfferRule | discharge

def paragraph : Topic → Paragraphs.Paragraph
  | .enrichment => ⟨.notion,1⟩
  | .partialOfferRule => ⟨.performance,4⟩
  | .discharge => ⟨.termination,1⟩

def part : Topic → Family.Part File Unit (Outcome × Nat)
  | .enrichment | .partialOfferRule => Family.part partialOffer offerInput Prod.fst
  | .discharge => Family.part settlement cashInput (fun r => book r.2)

theorem registered (i : Topic) : Paragraphs.Specializes (part i).localModel
    (Paragraphs.entry (paragraph i)).statement := by cases i <;> exact .direct

def valid (a : Assessment File Unit) := a.knownThrough.before a.cut = false

def model := Family.model part valid (fun _ _ => True)

private theorem paid_balance (f : File) :
    received f ≤ f.offer.due ∧ f.event.balance = f.offer.due - received f := by
  obtain ⟨h,event⟩ := f
  cases event <;> simp [received,Money.PaymentEvent.balance] <;> assumption

private theorem cash_exact (a : Assessment File Unit) (clock : valid a) (balance : Nat) :
    Composition.Witness settlement (cashInput a) (book balance) ↔ balance = a.history.event.balance := by
  obtain ⟨cap,rest⟩ := paid_balance a.history
  have admissible : settlement.admissible (cashInput a) := by
    refine ⟨clock,?_,?_⟩
    · change min _ a.history.offer.due ≤ a.history.offer.due + 0
      omega
    · exact Nat.min_le_right ..
  have unique (out : Account → Nat) (w : Composition.Witness settlement (cashInput a) out) :
      out = book a.history.event.balance := by
    obtain ⟨s,allow,rfl⟩ := w.1
    have second : s.second = 0 := allow.2.2.2
    have sum : s.first + s.second = min (received a.history) a.history.offer.due := allow.2.2.1
    rw [Nat.min_eq_left cap] at sum
    funext k
    cases k with
    | debt i =>
      cases i with
      | first => change a.history.offer.due - s.first = a.history.event.balance; omega
      | second => exact Nat.zero_sub _
    | unapplied => change received a.history - (s.first+s.second) = 0; omega
  constructor
  · intro w
    exact congrFun (unique _ w) (.debt .first)
  · rintro rfl
    obtain ⟨out,w⟩ := (registered .discharge).realizable (Paragraphs.entry (paragraph .discharge)).proved _ admissible
    exact unique out w ▸ w

theorem witness_exact (a : Assessment File Unit) (clock : valid a) (status : Outcome) (balance : Nat) :
    Composition.Witness model a (status,balance) ↔
      Composition.Witness partialOffer (offerInput a) status ∧ balance = a.history.event.balance := by
  rw [model,Family.witness_iff]
  constructor
  · rintro ⟨_,all⟩
    exact ⟨all .partialOfferRule trivial,(cash_exact a clock balance).mp (all .discharge trivial)⟩
  · rintro ⟨offer,amount⟩
    refine ⟨trivial,?_⟩
    intro i _
    cases i <;> first | exact offer | exact (cash_exact a clock balance).mpr amount

theorem jointly_realizable : JointlyRealizable model := by
  intro a clock
  obtain ⟨s,w⟩ := partialOffer_realizable (offerInput a) clock
  exact ⟨(s,_),(witness_exact a clock ..).mpr ⟨w,rfl⟩⟩

def applications : ParagraphSources.Applications Topic File Unit (Outcome × Nat) :=
  ⟨paragraph,part,registered⟩

def byParagraph := Family.model applications.atParagraph valid (fun _ _ => True)

theorem by_paragraph_realizable : JointlyRealizable byParagraph :=
  (applications.joint_iff valid (fun _ _ => True)).mpr jointly_realizable

theorem by_paragraph_exact (a : Assessment File Unit) (clock : valid a) (status : Outcome) (balance : Nat) :
    Composition.Witness byParagraph a (status,balance) ↔
      Composition.Witness partialOffer (offerInput a) status ∧ balance = a.history.event.balance :=
  (applications.witness_iff valid (fun _ _ => True) a (status,balance)).trans
    (witness_exact a clock status balance)

/-- Обе сверки используют один и тот же статус и один остаток требования. -/
theorem common_iff (a b : Assessment File Unit) (ca : valid a) (cb : valid b) :
    (∃ o, Composition.Witness model a o ∧ Composition.Witness model b o) ↔
      PartialOfferSources.agrees a.history.toHistory b.history.toHistory ∧
        a.history.event.balance = b.history.event.balance := by
  change _ ↔ PartialOfferSources.agrees (offerInput a).history (offerInput b).history ∧ _
  rw [← PartialOfferSources.shared_iff (offerInput a) (offerInput b) ca cb]
  constructor
  · rintro ⟨⟨s,n⟩,wa,wb⟩
    obtain ⟨sa,na⟩ := (witness_exact a ca s n).mp wa
    obtain ⟨sb,nb⟩ := (witness_exact b cb s n).mp wb
    exact ⟨⟨s,sa,sb⟩,na.symm.trans nb⟩
  · rintro ⟨⟨s,sa,sb⟩,same⟩
    exact ⟨(s,_),(witness_exact a ca ..).mpr ⟨sa,rfl⟩,(witness_exact b cb ..).mpr ⟨sb,same⟩⟩

/-- Фактическое принятие и уже произведённое зачисление могут иметь
разные даты. Для отказа проверяется конкретное заявленное основание. -/
inductive Response where | pending | accepted | refusedAsIncomplete

def responseFits (h : File) (r : Response) (s : Outcome) : Prop :=
  match r with
  | .accepted => True
  | .pending => h.event = .proposed
  | .refusedAsIncomplete => h.event = .proposed ∧ s = .refusalAllowed

theorem refusal_record (a : Assessment File Unit) (clock : valid a) (n : Nat) :
    (∃ o, Composition.Witness model a (o,n) ∧ responseFits a.history .refusedAsIncomplete o) ↔
      a.history.event = .proposed ∧ MayRefuseUnder311 a.history.enrichment a.history.offer ∧
        n = a.history.offer.due := by
  constructor
  · rintro ⟨o,w,event,rfl⟩
    obtain ⟨status,balance⟩ := (witness_exact a clock ..).mp w
    obtain ⟨scope,part,no⟩ := status.1
    rw [event] at balance
    exact ⟨event,⟨scope,part,fun ⟨src,yes⟩ => no src yes⟩,balance⟩
  · rintro ⟨event,may,rfl⟩
    obtain ⟨s,w⟩ := partialOffer_realizable (offerInput a) clock
    have forced : s = .refusalAllowed := w.2 .mayRefuse () .mayRefuse ⟨rfl,may⟩
    subst s
    exact ⟨.refusalAllowed,(witness_exact a clock ..).mpr ⟨w,by rw [event]; rfl⟩,event,rfl⟩

private def sample (custom paid : Bool) : Assessment File Unit :=
  let h : History := ⟨⟨False,False,fun s _ => custom = true ∧ s = .custom⟩,⟨100,40⟩⟩
  ⟨⟨h,if paid then .credited (by decide : 40 ≤ 100) else .proposed⟩,⟨1,0⟩,⟨1,0⟩,()⟩

example : ∃ o, Composition.Witness model (sample false false) (o,100) ∧
    responseFits (sample false false).history .refusedAsIncomplete o := by
  exact (refusal_record (sample false false) rfl 100).mpr ⟨rfl,⟨⟨id,id⟩,⟨by decide,by decide⟩,by rintro ⟨_,bad,_⟩; contradiction⟩,rfl⟩

example : Composition.Witness model (sample false true) (.refusalAllowed,60) ∧
    responseFits (sample false true).history .accepted .refusalAllowed := by
  let a := sample false true
  obtain ⟨s,w⟩ := partialOffer_realizable (offerInput a) rfl
  have no : MayRefuseUnder311 a.history.enrichment a.history.offer :=
    ⟨⟨id,id⟩,⟨by decide,by decide⟩,by rintro ⟨_,bad,_⟩; contradiction⟩
  have eq : s = .refusalAllowed := w.2 .mayRefuse () .mayRefuse ⟨rfl,no⟩
  exact ⟨(witness_exact (sample false true) rfl ..).mpr ⟨eq ▸ w,rfl⟩,trivial⟩

example : Composition.Witness model (sample true false) (.acceptanceRequired,100) ∧
    responseFits (sample true false).history .accepted .acceptanceRequired := by
  let a := sample true false
  obtain ⟨s,w⟩ := partialOffer_realizable (offerInput a) rfl
  have must : MustAcceptUnder311 a.history.enrichment a.history.offer :=
    ⟨⟨id,id⟩,⟨by decide,by decide⟩,.custom,rfl,rfl⟩
  have eq : s = .acceptanceRequired := w.2 .mustAccept () .mustAccept ⟨rfl,must⟩
  exact ⟨(witness_exact (sample true false) rfl ..).mpr ⟨eq ▸ w,rfl⟩,trivial⟩

end Obligations.Audit.PartialOfferDischarge
