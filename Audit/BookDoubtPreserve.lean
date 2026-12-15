import Audit.BookDoubtSource
namespace Obligations.Audit.BookDoubt
open IndependentGuarantee IndependentGuarantee.GuaranteeResponse
open Surety (Moment)
open BookAnnex (file doc Ground Cause reason cost)
open BookUnified (ledger105 burden)
set_option maxRecDepth 8192
set_option maxHeartbeats 4200000

open Consistency BookFill BookBankGap
open BookCashBankTests (snd2 check2 rates award2)
local notation "G" => guarantee String
local notation "Old" => guaranteeSource ledger105 "кандидат" snd2.review (snd2.suspension.get (by rfl))
local notation "T" => BookReadings.Terms.mk none IndependentGuarantee.AssignmentClause.prohibited
local notation "R" => BookReadings.sarbash

theorem common :
    ∃ v, (G).solved T R (Old) v ∧ (G).solved T R revised v := by
  obtain ⟨_,tr,_,h⟩ := guarantee_read ledger105 "кандидат" rates award2 snd2.review
    (snd2.suspension.get (by rfl)) T R check2 rfl rfl
  refine ⟨_,h,?_⟩
  intro i
  cases i
  · obtain ⟨⟨limit,claim⟩,w⟩ := IndependentGuaranteeConsistency.guarantee_realizable
      demandData (ready .call)
    have e : limit = some 400 := w.1.1.trans rfl
    have g : claim = .ok none := w.1.2.trans rfl
    rw [e,g] at w
    exact w
  · exact h .revision
  · exact h .assign
  · exact h .release
  · obtain ⟨z,w⟩ := GuaranteePacketConsistency.packet_realizable packetData (ready .packet)
    have eq : z = (.ok (.complete ⟨12,1⟩ ⟨13,1⟩),BookBank.review ledger105) :=
      Prod.ext (w.2 () () (.presentation _) rfl) (w.2 () () (.review _) rfl)
    rw [eq] at w
    exact w
  · obtain ⟨z,w⟩ := GuaranteeResponseConsistency.hold_realizable holdData (ready .hold)
    have eq : z = .payAfterHold debt := w.2 () () (.recorded _) rfl
    rw [eq] at w
    exact w
  · exact h .ending
  exact h .cover

theorem preserved (v : (G).values) : (G).solved T R (Old) v ↔ (G).solved T R revised v := by
  obtain ⟨y,l,r⟩ := common
  have valid := (guarantee_read ledger105 "кандидат" rates award2 snd2.review
    (snd2.suspension.get (by rfl)) T R check2 rfl rfl).1
  exact ⟨fun h => (Block.unique T R G (Old) valid y v l h) ▸ r,
    fun h => (Block.unique T R G revised ready y v r h) ▸ l⟩

end Obligations.Audit.BookDoubt
