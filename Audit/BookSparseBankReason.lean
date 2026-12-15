import Audit.BookSparseBankCases
import Audit.BookBankGapTests
namespace Obligations.Audit.BookFill.Sparse
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings
open Identity Versions ParagraphFields
set_option maxHeartbeats 800000
variable {I K : Type} {V : K → Type}
namespace BankRevision
open BookBankGap
open IndependentGuarantee.BeneficiaryLiability (Shares)
open GuaranteeResponseConsistency.Liability
variable (c : BookBankGap.Case) (d : Int)

open Revision
variable (base : Question → Reply)


theorem locked (h : prior base) : unified (rows fixedShares d) holdCharge base ↔ d = -1 := by
  rw [computed _ _ _ h.1]
  have no : base charge ≠ put charge (12,11) := by
    intro e
    have eq : ((4,3) : Nat × Nat) = (12,11) := put_inj (h.2.symm.trans e)
    contradiction
  exact ⟨fun a => a.elim And.left (fun b => (no (b.2 rfl)).elim),
    fun eq => .inl ⟨eq,fun _ => h.2⟩⟩

theorem free (h : prior base) : unified (rows fixedShares d) (fun _ => False) base ↔ d = -1 ∨ d = -9 := by
  simp [computed _ _ _ h.1]

theorem switch (h : prior base) :
    ∃ g o, sound g ∧ (∀ i, agrees (rows fixedShares (-9) i) g o) ∧
      minimalChange (rows fixedShares (-9)) base g ∧
      (∀ q, g q ≠ base q ↔ q = charge) ∧
      g charge = put charge (12,11) := by
  have yes := (free (-9) base h).mpr (.inr rfl)
  obtain ⟨g,o,safe,_,all,best⟩ := optimal _ _ _ h.1 yes
  have force : g charge = put charge (12,11) := by
    have fit : unified (rows fixedShares (-9)) holdCharge g :=
      ⟨g,o,safe,fun _ _ => rfl,fun i _ => all i⟩
    exact (((computed _ _ _ safe).mp fit).resolve_left (fun e => (by decide : (-9 : Int) ≠ -1) e.1)).2 rfl
  have diff : g charge ≠ base charge := by
    intro e
    have bad : ((4,3) : Nat × Nat) = (12,11) := put_inj (h.2.symm.trans (e.symm.trans force))
    contradiction
  refine ⟨g,o,safe,all,best,?_,force⟩
  intro q
  refine ⟨?_,by rintro rfl; exact diff⟩
  intro ne
  obtain ⟨ids,bad⟩ := (cause_exact _ _ _ _ h.1 safe all best).mp ne
  obtain ⟨⟨i,_,rfl⟩,_⟩ := involved _ _ _ _ h.1 safe all _ bad
  cases i
  · obtain ⟨x,w,a⟩ := safe fixedLoss fixedShares.admissible
    obtain ⟨y,v,b⟩ := h.1 fixedLoss fixedShares.admissible
    have e : x = y := (w.1.2 ⟨2,1,0⟩ rfl).symm.trans (v.1.2 _ rfl)
    exact (ne (a.trans ((congrArg (put fixedLoss) e).trans b.symm))).elim
  rfl
end BankRevision
end Obligations.Audit.BookFill.Sparse
