import Audit.BookLossExact
import Audit.BookSanctionTests

namespace Obligations.Audit.BookLossTests
open Consistency Composition BookPayments BookReadings BookSanctions BookPaymentLiabilityTests
open BookSanctionTests BookLoss

def cap (only consumer : Bool) : BookLoss.Limit String :=
  let no := ClaimTransfer.Statutory.Evidence.decided false h.known
  ⟨⟨"статут",only,some 50⟩,
    ⟨"предел",⟨1,0⟩,7,no,.decided consumer h.known,no,no,none⟩,50,false,consumer,false⟩

def trade : Damages.Trading := ⟨30,10,5,0⟩
def updated : Damages.File String String :=
  let yes := ClaimTransfer.Statutory.Evidence.decided true h.known
  let occurred := sourceFile.ref.occurred
  {sourceFile with
    heads := [⟨"вещь",occurred,yes,.actual (.established 23 h.known)⟩,
      ⟨"доход",occurred,yes,.profit yes trade⟩]
    infringerIncome := some ⟨occurred,yes,.established 17 h.known⟩}

def losses : FullDamagesConsistency.History String String :=
  ⟨updated,"вещь","доход",23,trade,17,[]⟩
def revised := {d with file := updated,loss := ⟨23,17,0,0⟩}
abbrev q := BookSanctions.context c h start b rs key "просрочка" revised sarbash policy

theorem admitted : valid q :=
  ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,by decide,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
    rfl,rfl,.inr ⟨16,rfl⟩,rfl,rfl,rfl,rfl,rfl⟩

theorem applicable (only consumer : Bool) : ready q (cap only consumer) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem original : (FullDamagesConsistency.model String String (String × Nat)).admissible
    ⟨losses,h.cut,h.known,()⟩ :=
  ⟨by decide,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

abbrev joined := limited (cap false false) c h start b xs rs key "просрочка" revised sarbash policy

theorem simultaneous : ∃ out, Witness joined BookPaymentLiabilityTests.atDate out ∧
    Witness (FullDamagesConsistency.model String String (String × Nat)) ⟨losses,h.cut,h.known,()⟩
      (⟨23,17,0,0⟩,40) ∧ out.1.1.2.combined = some ⟨4,16,20⟩ ∧
    application q (cap false false) out.1.1.2.choice out.2.2 = some (.ok ⟨4,16,7⟩) := by
  obtain ⟨out,w⟩ := limited_joint (cap false false) c h start b xs rs pass key "просрочка"
    different revised sarbash policy BookPaymentLiabilityTests.atDate
    ((limited_valid _ _ _ _ _ _ _ pass _ _ _ _ _).mpr ⟨admitted,applicable _ _⟩)
  have pick : out.1.1.2.choice = some 16 :=
    (filed _ admitted (doc := doc 16) rfl rfl _).mp w.1.1.1.2.1
  have law := ((Composition.witness_iff ..).mp ((Composition.witness_iff ..).mp
    ((Composition.witness_iff ..).mp w).1).1).2.1
  have balance := ((BookSanctions.witness_iff q _).mp law).2 .combined
  simp only [BookSanctions.law,pick] at balance
  refine ⟨out,w,(legacy q admitted losses rfl original _).mpr rfl,balance.1,?_⟩
  have bound : out.2.2 = fun n => min n (ceiling q (cap false false)) := w.1.2.1.2.1
  rw [pick,bound]
  rfl

example : CourtInterestSettlement.jointBalances (hearing q) (restricted q (cap true false)) 16
    (BookSanctions.account q) {} policy.relation = .ok ⟨4,16,3⟩ :=
  calculate q admitted _ (applicable true false) ⟨23,0,0,0⟩ rfl 16

example : CourtInterestSettlement.jointBalances (hearing q) (restricted q (cap false true)) 16
    (BookSanctions.account q) {} policy.relation = .ok ⟨4,16,20⟩ :=
  calculate q admitted _ (applicable false true) _ (untouched q admitted _ rfl) 16

end Obligations.Audit.BookLossTests
