import Audit.BookSyncCourt
namespace Obligations.Audit.BookSync
open BookFill BookFill.Intake BookReadings AssignedSetoff
open Surety (Moment)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
variable {P B T : Type} [DecidableEq P] [DecidableEq B] [DecidableEq T]
open Consistency Composition BookSetoffIntake
open BookPositive BookSemantic BookUnified BookLedger Versions Versions.Catalog
variable {I K : Type}

open Origin
open IndependentGuarantee.BeneficiaryLiability (Shares)

def hearingOf (x : Row) : Assessment PenaltyConsistency.CourtHistory Penalty.MinimumUnitReading :=
  ⟨x.hearing.history,x.hearing.cut,x.hearing.known,x.hearing.reading⟩
def lossOf (x : Row) : Assessment GuaranteeLossConsistency.History Unit :=
  ⟨x.loss.history,x.loss.cut,x.loss.known,x.loss.reading⟩

def legal (x : Row) :=
  (∃ n, PenaltyConsistency.court.possible (hearingOf x) n ∧ ∀ v, x.award = some v → n = v) ∧
  (∃ s, GuaranteeLossConsistency.model.possible (lossOf x) s ∧ ∀ v, x.amount = some v → (s.bank : Int) = v)

theorem fees (b : BankSource P) (u : Bool) :
    BookBankGap.result (bankData b) u = (b.award.grossLiability,b.award.grossLiability) := by
  have own := b.checked.2.2.2.2.2.2.2
  cases u <;> simp [BookBankGap.result,BookBankGap.gross,BookBankGap.cap,BookBankGap.full,
    bankData,BookBankGap.fromLedger,BookBank.liabilityCase,own.2.2.1,own.2.2.2.1]

theorem packet_legal (p : Packet String B) (b : Bool) (ok : usable p = true) :
    legal (Intake.row p b) := by
  obtain ⟨_,checks,bounds⟩ := (usable_exact _).mp ok
  refine ⟨⟨_,(Events.selection p.q checks.1 p.wish).1.1,?_⟩,?_⟩
  · intro v eq
    simp only [Intake.row] at eq
    split at eq
    · exact Option.some.inj eq
    contradiction
  let c := bankData p.bank
  cases h : p.difference with
  | none =>
    obtain ⟨s,w⟩ := GuaranteeLossConsistency.loss_realizable (BookBankGap.losses c) c.admissible
    exact ⟨s,w.1,by simp [Intake.row,h]⟩
  | some d =>
    unfold within at bounds
    rw [h] at bounds
    have works := (BookBankGap.test_exact c d sarbash).mp bounds
    obtain ⟨s,v,hs,hv,obs⟩ := (BookBankGap.works_exact ..).mp works
    obtain ⟨u,rfl⟩ := (BookBankGap.endpoints c v).mp hv
    have eq := obs d rfl
    change (s.bank : Int) - (BookBankGap.result (bankData p.bank) u).2 = d at eq
    rw [fees] at eq
    refine ⟨s,hs,?_⟩
    simp only [Intake.row,h,Option.map_some,Option.some.injEq]
    intro n e
    change some (d + (p.bank.award.grossLiability : Int)) = some n at e
    have e' := Option.some.inj e
    subst n
    dsimp only at eq
    omega

theorem sheet_legal (a : Input) (d : Int) (o : SheetFor a) (h : BookLedger.result a d o) :
    legal (readSheet a o) := by
  have acc := (posted_iff ..).mp (h.2.1 [])
  have allowed := (BookSanctions.filed _ BookSanctionTests.checked
    (doc := BookSanctionTests.doc 16) rfl (n := 16) rfl _).mpr rfl
  obtain ⟨s,v,⟨hs,_,_⟩,eq⟩ :=
    (BookBankGap.range_exact ..).mp (BookLedger.extract _ _ _ _ _ _ _ _ _ acc).1
  have bank := (BookLedger.decode _ _ _ _ _ _ _ _ _ acc).2.1
  rw [eq] at bank
  rw [actual_row a d o h]
  exact ⟨⟨_,allowed.1,fun _ e => Option.some.inj e⟩,s,hs,fun _ e => bank.trans (Option.some.inj e)⟩

end Obligations.Audit.BookSync
