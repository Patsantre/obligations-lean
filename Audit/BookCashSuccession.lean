import Audit.BookCashBridge

namespace Obligations.Audit.BookCash
open Consistency Composition PaymentAllocation DesignatedPayment BookWires BookRevaluation
open RecipientPayment ThirdPartyPayment
open Surety (Moment)
variable {K P I B L Q R : Type} {s : Sales K P I} [DecidableEq K] [DecidableEq B] [DecidableEq P]
variable (g : Dossier s B L) (p : Cash s Q R)
open BookRevaluation (Position)
open WireBook WireConsistency
variable (a z : Position) (days : Series)
open FundedSeries FundedSearch ThirdPartyCalendar
open ClaimTransfer.Bargain NoticeDiagnosis
open ReceiptCalendar (Demand)
variable {D : Type} [DecidableEq D] (r : Register D K P)
variable (ev : List (Attribution K P)) (qs : List (Observation P)) (ds : List Demand)

abbrev Continuation := FundedApplications.Result (history g p a) r (Dates ds)

def conserved (x : Result K P I) (y : Continuation g p a r ds) :=
  let i := p.tender.contract
  matchesShares x.2 y.payment ∧
  y.initial.account.holder = p.payer ∧
  y.initial.account.holderBalance = x.2.money.third.acquiredPrincipal ∧
  y.initial.account.retained = ((days g.horizon.cut.day).debts i).principal ∧
  y.initial.account.discharged = 0 ∧
  ∀ j, let b := (y.views j).state.account
       b.holderBalance + b.retained + b.discharged = (a.debts i).principal ∧
       b.remaining + b.discharged = x.2.money.third.acquiredPrincipal +
         ((days g.horizon.cut.day).debts i).principal

def continuation (x : Result K P I) :=
  let h := history g p a
  let m := FundedApplications.model h r ev (cut ds)
  ∃ b y, m.admissible b ∧ Witness m b y ∧ answer h r qs ds y ∧ conserved g p a days r ds x y

theorem compatible_iff (ok : inputs g p a z days) (follow : follows g p z days r)
    (x : Result K P I) (v : Witness (BookCash.model g p a z days) (date g) x) :
    continuation g p a days r ev qs ds x ↔ Confirmed (history g p a) r ev qs ds := by
  constructor
  · rintro ⟨b,y,valid,w,ans,_⟩
    exact ⟨b,y,valid,w,ans⟩
  rintro ⟨b,y,valid,w,ans⟩
  obtain ⟨⟨snap,initial,views⟩,_⟩ := (ParagraphSources.Applications.dated_iff ..).mp w
  have all := laws g p a z days x v
  have same := stable g p a z days r follow ok.2.2.2.1 x.2 y.payment (all .third) snap
  have link := (all .rights).1
  have seller := (same.2.1.symm.trans link.2.2.2.2.1).trans follow.2.2.1.symm
  refine ⟨b,y,valid,w,ans,same,initial.1,initial.2.1.trans same.2.2.symm,
    initial.2.2.1.trans seller,initial.2.2.2.1,?_⟩
  intro j
  have sum := (views j).2.2.2.2.2.1
  rw [seller,← same.2.2] at sum
  refine ⟨?_,sum⟩
  rw [Nat.add_comm _ ((y.views j).state.account.retained),ClaimTransfer.bothSharesAccounted]
  exact congrArg PaymentComponents.Debt.principal (preserved g.wires a p.tender.contract).1

def joined (choice : Option Nat) :=
  ∃ x, Witness (BookCash.model g p a z days) (date g) x ∧ x.1.sanctions.choice = choice ∧
    continuation g p a days r ev qs ds x

theorem joined_iff (ok : inputs g p a z days) (follow : follows g p z days r)
    (covers : Covered qs ds) (choice : Option Nat) :
    joined g p a z days r ev qs ds choice ↔
      BookSanctions.allowed (docket g days) choice ∧
      FundedCalendar.test (history g p a) r ev qs ds = some true := by
  rw [FundedSearch.exact _ _ _ _ _ covers,← BookCash.extend g p a z days ok]
  constructor
  · rintro ⟨x,v,pick,run⟩
    exact ⟨⟨x,v,pick⟩,(compatible_iff g p a z days r ev qs ds ok follow x v).mp run⟩
  · rintro ⟨⟨x,v,pick⟩,run⟩
    exact ⟨x,v,pick,(compatible_iff g p a z days r ev qs ds ok follow x v).mpr run⟩

theorem joint_refusal (ok : inputs g p a z days) (follow : follows g p z days r)
    (covers : Covered qs ds) (u : Refusal) (scope : isolated g p days u) (choice : Option Nat) :
    (∃ o, refusalLaw g days u o ∧ joined g p a z days r ev qs ds choice) ↔
      BookSanctions.allowed (docket g days) choice ∧
      FundedCalendar.test (history g p a) r ev qs ds = some true := by
  rw [← joined_iff g p a z days r ev qs ds ok follow covers]
  obtain ⟨o,h⟩ := refusal g p a z days u ok scope
  exact ⟨fun ⟨_,_,v⟩ => v,fun v => ⟨o,h,v⟩⟩

end Obligations.Audit.BookCash
