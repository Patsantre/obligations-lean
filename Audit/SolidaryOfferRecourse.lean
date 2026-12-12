import Audit.SolidaryPartialOffer
import Audit.SolidaryPaymentHistory

namespace Obligations.Audit.SolidaryOfferRecourse
open Consistency PluralObligation Recourse SolidaryPartialOffer

def book (a : Assessment (SolidaryPartialOffer.File n) Unit) :=
  PluralConsistency.ledger (pluralFacts a.history) a.cut

theorem attributed (a : Assessment (SolidaryPartialOffer.File n) Unit) (ok : valid a) (i : Fin n) :
    (book a).attributed i = if a.history.payer = i then PartialOfferDischarge.received a.history.toFile else 0 := by
  have visible := ok.2.1
  cases ev : a.history.event with
  | proposed => simp [book,PluralConsistency.ledger,PluralConsistency.eventsAt,pluralFacts,ev,
      Account.start,Account.attributed,PartialOfferDischarge.received]
  | credited cap =>
    simp [book,PluralConsistency.ledger,PluralConsistency.eventsAt,pluralFacts,ev,visible,
      Account.start,Account.afterEvent,Account.post,Account.attributed,Account.creditable,Account.claimAmount,
      Account.remaining,Account.received,PartialOfferDischarge.received,Nat.min_eq_left cap]

def inside (a : Assessment (SolidaryPartialOffer.File n) Unit) (members : Parties P n)
    (shares : Division n a.history.offer.due) (recovery : Recovery shares a.history.payer)
    (paidBack : Fin n → Nat) : Assessment (RecourseConsistency.History P n a.history.offer.due) Unit :=
  ⟨⟨members,shares,a.history.payer,a.history.paymentDay,recovery,paidBack⟩,a.cut,a.knownThrough,()⟩

/-- Для зарегистрированной модели полного исполнения нужен тот же внешний
остаток. Это ограничение постановки вопроса, а не отказ в частичном регрессе. -/
theorem full_extension (a : Assessment (SolidaryPartialOffer.File n) Unit) (ok : valid a)
    (o : SolidaryPartialOffer.Outcome n) (w : Composition.Witness SolidaryPartialOffer.model a o)
    (members : Parties P n) (shares : Division n a.history.offer.due)
    (recovery : Recovery shares a.history.payer) (paidBack : Fin n → Nat) :
    (∃ y, Composition.Witness RecourseConsistency.model (inside a members shares recovery paidBack) y ∧
      y.externalBalance = o.balance ∧ ∀ i, afterFullPayment (book a) shares members id a.history.payer i recovery (paidBack i) =
        match y.internalBalance i with
        | none => .error "Нужен порядок распределения остатка"
        | some amount => .ok (Money.paymentDuty (y.member i) y.payer id amount)) ↔
      PartialOfferDischarge.received a.history.toFile = a.history.offer.due := by
  have bal := ((Family.witness_iff ..).mp w).1.1
  change o.balance = a.history.event.balance at bal
  have sum : a.history.event.balance + PartialOfferDischarge.received a.history.toFile = a.history.offer.due := by
    cases ev : a.history.event with
    | proposed => simp [PartialOfferDischarge.received,ev,Money.PaymentEvent.balance]
    | credited cap => simp [PartialOfferDischarge.received,ev,Money.PaymentEvent.balance]; omega
  constructor
  · rintro ⟨y,wy,eq,_⟩
    have zero := wy.1.1
    omega
  · intro paid
    obtain ⟨y,wy⟩ := RecourseConsistency.recourse_realizable (inside a members shares recovery paidBack) ⟨ok.1,ok.2.1⟩
    have zero := wy.1.1
    have one : (book a).attributed a.history.payer = a.history.offer.due := by
      simpa [attributed a ok] using paid
    exact ⟨y,wy,by omega,fun i => RecourseConsistency.witness_reads_paid_book wy.2 _ one i⟩

/-- При двух должниках позднейшая трактовка допускает расчёт до полного
погашения. Вычисляется внутреннее требование по той же книге. -/
theorem pair_claim (a : Assessment (SolidaryPartialOffer.File 2) Unit) (ok : valid a)
    (o : SolidaryPartialOffer.Outcome 2) (w : Composition.Witness SolidaryPartialOffer.model a o)
    (members : Parties P 2) (shares : Division 2 a.history.offer.due) (paidBack : Nat) :
    let payer := a.history.payer
    let other := SolidaryPaymentHistory.other payer
    betweenTwo (book a) shares members id payer other paidBack =
      Money.paymentDuty (members.member other) (members.member payer) id
        (a.history.offer.due - o.balance - shares.amount payer - paidBack) := by
  dsimp only
  simp only [betweenTwo,SolidaryPaymentHistory.PartialRecourse.other_distinct,if_false,
    initialExcess,attributed a ok,if_pos rfl]
  have bal := ((Family.witness_iff ..).mp w).1.1
  change o.balance = a.history.event.balance at bal
  rw [bal]
  cases ev : a.history.event with
  | proposed => simp [PartialOfferDischarge.received,ev,Money.PaymentEvent.balance]
  | credited cap =>
    simp only [PartialOfferDischarge.received,ev,Money.PaymentEvent.balance]
    rw [show a.history.offer.due - (a.history.offer.due - a.history.offer.offered) = a.history.offer.offered by omega]
    simp

def later (a : Assessment (SolidaryPartialOffer.File 2) Unit)
    (members : Parties P 2) (shares : Division 2 a.history.offer.due) (paidBack : Fin 2 → Nat) :
    Assessment (SolidaryPaymentHistory.PartialRecourse.File P) Unit :=
  ⟨⟨pluralFacts a.history,members,shares,paidBack⟩,a.cut,a.knownThrough,()⟩

theorem later_extension (a : Assessment (SolidaryPartialOffer.File 2) Unit) (ok : valid a)
    (o : SolidaryPartialOffer.Outcome 2) (w : Composition.Witness SolidaryPartialOffer.model a o)
    (members : Parties P 2) (shares : Division 2 a.history.offer.due) (paidBack : Fin 2 → Nat) :
    ∃ y, Composition.Witness (SolidaryPaymentHistory.PartialRecourse.model P)
        (later a members shares paidBack) y ∧
      y.1.balance = o.balance ∧ ∀ i amount, y.1.passes i amount ↔ o.passes i amount := by
  let v := later a members shares paidBack
  obtain ⟨y,wy⟩ := SolidaryPaymentHistory.PartialRecourse.partial_recourse_joint v
    ((SolidaryPaymentHistory.PartialRecourse.same_admissible v).mpr ⟨ok.1,ok.2.2⟩)
  have old := ((Family.witness_iff ..).mp w).2 Topic.solidarity trivial
  have new := ((Composition.witness_iff ..).mp wy).1
  have equal : y.1.balance = o.balance := new.1.2.1.trans old.1.2.1.symm
  refine ⟨y,wy,equal,fun i amount => ?_⟩
  have lhs := new.1.2.2 i amount
  have rhs := old.1.2.2 i amount
  rw [equal] at lhs
  exact lhs.trans rhs.symm

private def scenario (amount : Nat) (within : amount ≤ 100) (credited : Bool) :
    Assessment (SolidaryPartialOffer.File 2) Unit :=
  let tender : PartialPerformanceConsistency.History := ⟨⟨False,False,fun _ _ => False⟩,⟨100,amount⟩⟩
  let offer : PartialOfferDischarge.File := ⟨tender,if credited then .credited within else .proposed⟩
  ⟨⟨offer,by decide,{solidarityByLawOrContract := true},1,⟨1,0⟩,0,.limitationPleaded,
    fun _ => ⟨True,True,False⟩,False⟩,⟨1,0⟩,⟨1,0⟩,()⟩

private def members : Parties (Option (Fin 2)) 2 :=
  ⟨by decide,some,fun _ _ => Option.some.inj,none,fun _ => by simp⟩

private def internalClaim (amount : Nat) (within : amount ≤ 100) (credited : Bool) (refunded : Nat) :=
  betweenTwo (book (scenario amount within credited)) (Division.equal 2 50) members id 1 0 refunded

example : internalClaim 70 (by decide) false 0 = none ∧
    internalClaim 40 (by decide) true 0 = none ∧
    internalClaim 70 (by decide) true 0 = some ⟨some 0,some 1,.perform 20⟩ ∧
    internalClaim 70 (by decide) true 6 = some ⟨some 0,some 1,.perform 14⟩ := ⟨rfl,rfl,rfl,rfl⟩

theorem full_registered (P : Type) (n face : Nat) :
    Paragraphs.Specializes (RecourseConsistency.model (P := P) (n := n) (face := face))
      (Paragraphs.entry ⟨.performance,21⟩).statement := by
  repeat first | exact .direct | apply Paragraphs.Specializes.typeArg | apply Paragraphs.Specializes.arg

example : let a := scenario 100 (by decide) true
    ∃ o y, Composition.Witness SolidaryPartialOffer.model a o ∧
      Composition.Witness RecourseConsistency.model (inside a members (Division.equal 2 50) .ordinary (fun _ => 6)) y ∧
      o.balance = 0 ∧ y.internalBalance 0 = some 44 := by
  intro a
  have ok : valid a := ⟨rfl,rfl,Or.inl rfl⟩
  obtain ⟨o,w⟩ := SolidaryPartialOffer.jointly_realizable a ok
  obtain ⟨y,wy,equal,_⟩ := (full_extension a ok o w members (Division.equal 2 50) .ordinary (fun _ => 6)).mpr rfl
  exact ⟨o,y,w,wy,equal.symm.trans wy.1.1,wy.1.2.2.2.1 0⟩

end Obligations.Audit.SolidaryOfferRecourse
