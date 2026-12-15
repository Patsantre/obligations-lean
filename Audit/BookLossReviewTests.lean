import Audit.BookLossReview
import Audit.BookLossTests

namespace Obligations.Audit.BookLossReviewTests
open Consistency Composition BookPayments BookReadings BookSanctions BookPaymentLiabilityTests
open BookSanctionTests BookLoss BookLossTests

def yes := ClaimTransfer.Statutory.Evidence.decided true h.known
def review : Damages.CreditorConduct.Review String String :=
  ⟨updated.ref,"снижение","рубль",.allDamages,⟨3,0⟩,none,
    [.increasedLoss yes yes],some ⟨40,30,h.known⟩⟩
def j : CreditorFaultConsistency.History String String :=
  ⟨review,.increase yes yes,⟨40,30,h.known⟩,40,0⟩
def afterReview := {revised with file := {updated with creditorConduct := [review]},loss := ⟨23,17,0,10⟩}
abbrev current := BookSanctions.context c h start b rs key "просрочка" afterReview sarbash policy

theorem ok : valid current :=
  ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,by decide,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
    rfl,rfl,.inr ⟨16,rfl⟩,rfl,rfl,rfl,rfl,rfl⟩

theorem aligned : linked current j := by
  apply (LossReview.candidate_iff ..).mpr
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,by decide,by decide,by decide⟩

abbrev combined := reviewModel (cap false false) c h start b xs rs key "просрочка"
  afterReview sarbash policy j losses

theorem input : combined.admissible BookPaymentLiabilityTests.atDate :=
  ⟨(limited_valid _ _ _ _ _ _ _ pass _ _ _ _ _).mpr ⟨ok,applicable false false⟩,
    aligned,rfl,rfl,original⟩

theorem simultaneous : ∃ out, Witness combined BookPaymentLiabilityTests.atDate out ∧
    out.2.2 = 40 ∧ out.1.2.2 = 10 ∧ out.1.1.1.2 = .ok (⟨23,17,0,10⟩,30) ∧
    out.1.1.1.1.2.combined = some ⟨4,16,10⟩ ∧
    application current (cap false false) out.1.1.1.1.2.choice out.1.1.2.2 = some (.ok ⟨4,16,7⟩) := by
  obtain ⟨out,w⟩ := BookLoss.joint _ _ _ _ _ _ _ pass _ _ different _ _ _ _ _ _ input
  have pick : out.1.1.1.1.2.choice = some 16 :=
    (filed _ ok (doc := doc 16) rfl rfl _).mp w.1.1.1.1.1.2.1
  have balance : law current .combined out.1.1.1.1.2 :=
    w.2 (.inl (.inl (.inl (.inl (.inr .combined)))))
      (.inl (.inl (.inl (.inl (.inr .combined)))))
      (.inl (.inl (.inl (.inl (.inr (law current .combined)))))) ⟨rfl,rfl⟩
  simp only [law,pick] at balance
  refine ⟨out,w,w.1.2.2.2.1,congrArg Prod.snd w.1.1.2.2.1,w.1.1.1.1.2.2,balance.1,?_⟩
  have bound : out.1.1.2.2 = fun n => min n (ceiling current (cap false false)) :=
    w.1.1.1.2.1.2.1
  rw [pick,bound]
  rfl

end Obligations.Audit.BookLossReviewTests
