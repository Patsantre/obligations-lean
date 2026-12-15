import Audit.BookSyncFull
namespace Obligations.Audit.BookCaseKey
open BookFill BookFill.Intake BookReadings AssignedSetoff
open Surety (Moment)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
variable {P B T : Type} [DecidableEq P] [DecidableEq B] [DecidableEq T]
open Consistency Composition BookSetoffIntake
open BookPositive BookSemantic BookUnified BookLedger Versions Versions.Catalog
variable {I K : Type}
open IndependentGuarantee.BeneficiaryLiability (Shares)
open BookSync (mainRow readSheet legal hearingOf lossOf effects)

structure Ref where
  court : Events.CourtId String
  bank : Events.BankId String
  deriving DecidableEq

def source (q : BookSanctions.Case String String) (l : BookBank.Ledger String) : Ref :=
  ⟨((BookSanctions.account q).ref,q.interest.cut,q.interest.knownThrough),
    (l.contract.bank,l.contract.id,l.contract.request,l.debt,l.principal,l.beneficiary,BookBank.finalDay l)⟩

def primary := source (BookSanctionTests.ctx BookSanctionTests.policy)
  (BookCashBankTests.L BookCashBankTests.over)

def fromForm (z : Desk.Form String B) := source z.q z.bank.ledger
def fromPacket (p : Packet String B) := source p.q p.bank.ledger

theorem trace (p : Packet String B) (z : Desk.Form String B) (h : validForm p z) :
    fromPacket p = fromForm z := congrArg fromForm h.1.1

theorem origin {r : Profile} (s : Origin.Source String r) :
    source s.court s.bank.ledger = ⟨Origin.courtKey s,Origin.bankKey s.bank⟩ := rfl

theorem original : primary = fromPacket (Examples.series (15,true)) := rfl

abbrev Court := Events.CourtId String × Stamp PenaltyConsistency.CourtHistory Penalty.MinimumUnitReading
abbrev Bank := Events.BankId String × Stamp GuaranteeLossConsistency.History Unit

def court (u : Ref) (x : Row) : Court := (u.court,x.hearing)
def bank (u : Ref) (x : Row) : Bank := (u.bank,x.loss)
def agree (u : Ref) (x : Row) (v : Ref) (y : Row) :=
  (court u x = court v y → sameWhenKnown x.award y.award) ∧
  (bank u x = bank v y → sameWhenKnown x.amount y.amount)

theorem weaken (u v : Ref) (x y : Row) (h : compatibleRows x y) : agree u x v y :=
  ⟨fun eq => h.1 (congrArg Prod.snd eq),fun eq => h.2 (congrArg Prod.snd eq)⟩

theorem same (u : Ref) (x y : Row) : agree u x u y ↔ compatibleRows x y := by
  simp only [agree,court,bank,Prod.mk.injEq,true_and,compatibleRows]

structure Register where
  hearings : Court → Option (Option Nat)
  losses : Bank → Option Int

variable (refs : I → Ref) (rs : I → Row)
def exactRegister (k : Register) :=
  (∀ key v, k.hearings key = some v ↔ ∃ i, court (refs i) (rs i) = key ∧ (rs i).award = some v) ∧
  (∀ key v, k.losses key = some v ↔ ∃ i, bank (refs i) (rs i) = key ∧ (rs i).amount = some v)

def consistent := ∀ i j, agree (refs i) (rs i) (refs j) (rs j)

theorem register_iff : (∃ k, exactRegister refs rs k) ↔ consistent refs rs := by
  constructor
  · rintro ⟨k,a,b⟩ i j
    exact ⟨fun e _ _ h g => Option.some.inj (((a _ _).mpr ⟨i,e,h⟩).symm.trans ((a _ _).mpr ⟨j,rfl,g⟩)),
      fun e _ _ h g => Option.some.inj (((b _ _).mpr ⟨i,e,h⟩).symm.trans ((b _ _).mpr ⟨j,rfl,g⟩))⟩
  intro ok
  obtain ⟨c,h⟩ := Desk.registry (fun i => court (refs i) (rs i)) (fun i => (rs i).award)
    (fun i j => (ok i j).1)
  obtain ⟨b,g⟩ := Desk.registry (fun i => bank (refs i) (rs i)) (fun i => (rs i).amount)
    (fun i j => (ok i j).2)
  exact ⟨⟨c,b⟩,h,g⟩

end Obligations.Audit.BookCaseKey
