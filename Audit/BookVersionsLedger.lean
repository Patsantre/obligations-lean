import Audit.BookVersionsLeast
namespace Obligations.Audit.BookFill.Versions
open Consistency Composition BookReadings BookChronology Identity Documents
open ParagraphFields BookPropagation
variable {P I : Type} [DecidableEq P] {r : Profile}

open Origin
open BookBankGap (result lo hi)
variable (src : I → Source P r)
local notation "Docs" => inputs src
local notation "Books" => books src
local notation "Ties" => ties src
local notation "Linked" => linkedTopic (books src) (ties src)

def fee (s : Source P r) := s.bank.award.grossLiability

theorem fixed_fee (s : Source P r) (u : Bool) :
    result (docs s).bank u = (fee s,fee s) := by
  have own := s.bank.checked.2.2.2.2.2.2.2
  cases u <;> simp [BookBankGap.result,BookBankGap.gross,BookBankGap.cap,BookBankGap.full,
    docs,bankData,BookBankGap.fromLedger,BookBank.liabilityCase,own.2.2.1,own.2.2.2.1,fee]

theorem amount_exact (s : Source P r) (x : Choice) :
    Documents.allowed (docs s) x ↔
      (lo (docs s).bank ≤ x.bankPart ∧ x.bankPart ≤ hi (docs s).bank) ∧
      x.fee = (fee s,fee s) ∧
      ∀ n, s.difference = some n → (x.bankPart : Int) = n + fee s := by
  constructor
  · rintro ⟨l,u,⟨b,h⟩,eq⟩
    rw [fixed_fee] at h
    refine ⟨⟨l,u⟩,h,?_⟩
    intro n e
    have a := eq n e
    rw [h] at a
    dsimp only at a
    omega
  rintro ⟨⟨l,u⟩,h,eq⟩
  refine ⟨l,u,⟨false,h.trans (fixed_fee s false).symm⟩,?_⟩
  intro n e
  rw [h,eq n e]
  simp

theorem fee_equal (i j : I) (same : linkedTopic Books Ties i j .liability) :
    fee (src i) = fee (src j) := by
  have h : query (src i).book [] bank22 = query (src j).book [] bank22 := same.2
  rw [(src i).fee,(src j).fee] at h
  have inj (a b : Assessment GuaranteeResponseConsistency.Liability.Account Unit)
      (e : (⟨bank22,PUnit.unit,a⟩ : Question) = ⟨bank22,PUnit.unit,b⟩) : a = b := by
    injection e
  have eq := congrArg Assessment.history (inj _ _ h)
  have f := (fixed_fee (src i) false).symm
  have g := fixed_fee (src j) false
  change (docs (src i)).bank.charge = (docs (src j)).bank.charge at eq
  have val : result (docs (src i)).bank false = result (docs (src j)).bank false := by
    unfold BookBankGap.result BookBankGap.gross BookBankGap.cap BookBankGap.full
    rw [eq]
  exact congrArg Prod.fst (f.trans (val.trans g))

end Obligations.Audit.BookFill.Versions
