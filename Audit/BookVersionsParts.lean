import Audit.BookVersionsLedger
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

def question (i : I) := (reference src i,query (books src i) [] bank20)

theorem same_question (i j : I) :
    question src i = question src j ↔ linkedTopic Books Ties i j .distribution := by
  rw [question,question,Prod.mk.injEq]
  exact Iff.rfl

theorem same_bounds (i j : I) (same : question src i = question src j) :
    lo ((Docs) i).bank = lo ((Docs) j).bank ∧ hi ((Docs) i).bank = hi ((Docs) j).bank := by
  have h : query (src i).book [] bank20 = query (src j).book [] bank20 :=
    ((same_question ..).mp same).2
  rw [(src i).describes.source,(src j).describes.source] at h
  have inj (a b : Assessment GuaranteeLossConsistency.History Unit)
      (e : (⟨bank20,PUnit.unit,a⟩ : Question) = ⟨bank20,PUnit.unit,b⟩) : a = b := by
    injection e
  have eq : ((Docs) i).bank.loss = ((Docs) j).bank.loss :=
    congrArg Assessment.history (inj _ _ h)
  unfold BookBankGap.lo BookBankGap.hi
  rw [eq]
  exact ⟨rfl,rfl⟩

def sameParts :=
  ∀ i j n m, question src i = question src j →
    (src i).difference = some n → (src j).difference = some m →
      n + (fee (src i) : Int) = m + (fee (src j) : Int)

def serves (i : I) (v : Nat) :=
  (lo ((Docs) i).bank ≤ v ∧ v ≤ hi ((Docs) i).bank) ∧
  ∀ n, (src i).difference = some n → (v : Int) = n + fee (src i)

theorem individually (i : I) : ∃ v, serves src i v := by
  obtain ⟨x,h⟩ := Universal.viable (src i)
  have ok := (amount_exact _ _).mp h
  exact ⟨x.bankPart,ok.1,ok.2.2⟩

theorem amount_for (same : sameParts src) (key : _ × Question) :
    ∃ v, ∀ i, question src i = key → serves src i v := by
  by_cases seen : ∃ i n, question src i = key ∧ (src i).difference = some n
  · obtain ⟨i,n,id,e⟩ := seen
    obtain ⟨v,h,eq⟩ := individually src i
    refine ⟨v,?_⟩
    intro j ref
    have common := id.trans ref.symm
    obtain ⟨l,u⟩ := same_bounds src i j common
    exact ⟨by rw [← l,← u]; exact h,fun m f => (eq n e).trans (same i j n m common e f)⟩
  by_cases used : ∃ i, question src i = key
  · obtain ⟨i,id⟩ := used
    obtain ⟨v,h,_⟩ := individually src i
    refine ⟨v,?_⟩
    intro j ref
    obtain ⟨l,u⟩ := same_bounds src i j (id.trans ref.symm)
    exact ⟨by rw [← l,← u]; exact h,fun m f => False.elim (seen ⟨j,m,ref,f⟩)⟩
  exact ⟨0,fun j e => False.elim (used ⟨j,e⟩)⟩

end Obligations.Audit.BookFill.Versions
