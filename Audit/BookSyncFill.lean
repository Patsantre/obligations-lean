import Audit.BookSyncUniform
namespace Obligations.Audit.BookSync
open BookFill BookFill.Intake BookReadings AssignedSetoff
open Surety (Moment)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
variable {P B T : Type} [DecidableEq P] [DecidableEq B] [DecidableEq T]
open Consistency Composition BookSetoffIntake
open BookPositive BookSemantic BookUnified BookLedger Versions Versions.Catalog
variable {I K : Type}

open Origin BookBankGap
open IndependentGuarantee.BeneficiaryLiability (Shares)

def report (p : Packet String B) (s : Shares) :=
  sheet s (p.bank.award.grossLiability,p.bank.award.grossLiability)

theorem fill_packet (p : Packet String B) (hold : Bool) (ok : usable p = true)
    (x : Option Nat) (s : Shares)
    (hc : PenaltyConsistency.court.possible (hearingOf (Intake.row p hold)) x)
    (hb : GuaranteeLossConsistency.model.possible (lossOf (Intake.row p hold)) s)
    (c : ∀ v, (Intake.row p hold).award = some v → x = v)
    (b : ∀ v, (Intake.row p hold).amount = some v → (s.bank : Int) = v) :
    BookSanctions.allowed p.q x ∧
      possible (bankData p.bank) p.difference sarbash (report p s) := by
  constructor
  · by_cases h : p.q.terms.record = none
    · exact ⟨hc,.inl h⟩
    have seen : p.q.terms.record.isSome = true := by
      cases e : p.q.terms.record <;> simp_all
    rw [c (Events.decideAmount p.q p.wish) (by simp [Intake.row,seen])]
    exact (Events.selection _ ((usable_exact _).mp ok).2.1.1 _).1
  apply (range_exact ..).mpr
  refine ⟨s,_,⟨hb,(endpoints (bankData p.bank) _).mpr ⟨false,(fees _ _).symm⟩,?_⟩,rfl⟩
  intro d hit
  have eq := b (d + (p.bank.award.grossLiability : Int)) (by simp [Intake.row,hit])
  dsimp only
  omega

theorem fill_sheet (a : Input) (d : Int) (o : SheetFor a) (h : BookLedger.result a d o)
    (s : Shares) (hb : GuaranteeLossConsistency.model.possible (lossOf (readSheet a o)) s)
    (b : ∀ v, (readSheet a o).amount = some v → (s.bank : Int) = v) :
    bankAt o = sheet s (0,0) := by
  have acc := (posted_iff ..).mp (h.2.1 [])
  have bank := (BookLedger.extract _ _ _ _ _ _ _ _ _ acc).1
  obtain ⟨m,_,sum,z,_,eq⟩ := (ledger_range (BookCashBankTests.L BookCashBankTests.over)
    BookCashBankTests.award2 50 none BookCashBankTests.check2.2.2.2.2.2.2.2 d sarbash
    (by decide) (by intro _ bad; contradiction) _).mp bank
  have sb := b (bankAt o .bank) rfl
  rw [eq] at sb
  change (s.bank : Int) = m.bank at sb
  have total : s.bank + s.principal + s.surety = 50 := hb.1.1
  have zero : s.surety ≤ 0 := hb.1.2.2.2
  have same : s = m := by
    cases s; cases m
    simp only [Shares.mk.injEq] at *
    omega
  subst s
  exact eq

end Obligations.Audit.BookSync
