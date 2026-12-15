import Audit.BookThirdRegisterOffer
namespace Obligations.Audit.BookThirdRegister
open ThirdPartyPayment BookPayer
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

open BookFill.ChargeTests SubstitutePerformance DefectiveDelivery RecipientPayment

def sales := BookRevaluation.frame BookWireTests.sales counter.before
def bill (p : Proposal) (b : SarbashBasis) : Case sales :=
  ⟨(historyAt counter).payment.file.opening,.first,"плательщик",
    by change "плательщик" ≠ "Д"; decide,by change "плательщик" ≠ "К"; decide,
    offer p,⟨p.late,rfl⟩,b.internal,none⟩

structure Version where
  proposal : Proposal
  basis : SarbashBasis
  setoff : Setoff (bill proposal basis)
  deposit : Deposit (bill proposal basis)
  delivery : DeliveryCase (sales.sale .first)

structure Parties where
  defect : Option String
  delay : Option String
  isolated : Option String
  concurrent : Bool
  deriving DecidableEq

def parties (v : Version) : Parties :=
  let c := v.delivery
  ⟨c.forDefect,c.forOwnDelay,literal c,
    c.hasDefect && (c.entrustment == .absent || c.statutoryPerformerLiability) &&
      decide (c.dueDay < c.deliveredOn) && c.ownDelayAttributableToSeller⟩

def responsible (v : Version) (p : Parties) :=
  p.defect = v.delivery.forDefect ∧ p.delay = v.delivery.forOwnDelay ∧
  p.isolated = literal v.delivery ∧
  (p.concurrent = true ↔ p.defect = some v.delivery.performer ∧ p.delay = some sales.seller)

theorem responsibleExact (v : Version) (p : Parties) :
    responsible v p ↔ p = parties v := by
  have law := separate_claims v.delivery
  change (_ ∧ v.delivery.forOwnDelay = some sales.seller) ↔ _ at law
  rcases p with ⟨d,l,i,b⟩
  simp only [responsible,parties,Parties.mk.injEq,Bool.and_eq_true,Bool.or_eq_true,
    decide_eq_true_eq,beq_iff_eq,and_assoc]
  apply and_congr_right
  rintro rfl
  apply and_congr_right
  rintro rfl
  apply and_congr_right
  intro _
  rw [law]
  conv => rhs; rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true,Bool.or_eq_true,
    decide_eq_true_eq,beq_iff_eq,and_assoc]

abbrev Events := Option AmountOnDay × Option AmountOnDay × Option AmountOnDay × Option AmountOnDay

def events (v : Version) (day : Nat) : Events :=
  let g := grounds v.proposal
  (offset v.setoff day g.listed,offset v.setoff day g.required,
    lodged v.deposit day g.listed,lodged v.deposit day g.required)

def methods (v : Version) (d : Nat) (g : Grounds) (e : Events) :=
  e.1 = v.setoff.eventAsOf d ∧ e.2.1 = offset v.setoff d g.required ∧
  e.2.2.1 = v.deposit.eventAsOf d ∧ e.2.2.2 = lodged v.deposit d g.required

theorem methodsExact (v : Version) (d : Nat) (e : Events) :
    methods v d (grounds v.proposal) e ↔ e = events v d := by
  have k : (grounds v.proposal).listed = (bill v.proposal v.basis).offer.mustAccept :=
    (correct v.proposal).2.1
  rcases e with ⟨_,_,_,_⟩
  simp only [methods,events,k,offset_exact,deposit_exact,Prod.mk.injEq]

end Obligations.Audit.BookThirdRegister
