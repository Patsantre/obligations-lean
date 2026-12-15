import Audit.BookVersionsUniform
namespace Obligations.Audit.BookFill.Versions
open Consistency Composition BookReadings BookChronology Identity Documents
open ParagraphFields BookPropagation
variable {P I : Type} [DecidableEq P] {r : Profile}

open Origin Sales.Timed Paragraphs ParagraphSources BookSuretyPayment
variable (src : I → Source P r)
local notation "Docs" => inputs src
open BookBankGap (lo hi result)

def bankFacts (i : I) := query (src i).book [] bank20

def awardsAgree := ∀ i j, query (src i).book [] relief = query (src j).book [] relief →
  (src i).penalty = (src j).penalty

theorem fee_by_input (i j : I) (same : query (src i).book [] bank22 = query (src j).book [] bank22) :
    fee (src i) = fee (src j) := by
  have h : query (src i).book [] bank22 = query (src j).book [] bank22 := same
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

theorem bounds_by_input (i j : I) (same : bankFacts src i = bankFacts src j) :
    lo ((Docs) i).bank = lo ((Docs) j).bank ∧ hi ((Docs) i).bank = hi ((Docs) j).bank := by
  have h : query (src i).book [] bank20 = query (src j).book [] bank20 :=
    same
  rw [(src i).describes.source,(src j).describes.source] at h
  have inj (a b : Assessment GuaranteeLossConsistency.History Unit)
      (e : (⟨bank20,PUnit.unit,a⟩ : Question) = ⟨bank20,PUnit.unit,b⟩) : a = b := by
    injection e
  have eq : ((Docs) i).bank.loss = ((Docs) j).bank.loss :=
    congrArg Assessment.history (inj _ _ h)
  unfold BookBankGap.lo BookBankGap.hi
  rw [eq]
  exact ⟨rfl,rfl⟩

def sharesAgree :=
  ∀ i j n m, bankFacts src i = bankFacts src j →
    (src i).difference = some n → (src j).difference = some m →
      n + (fee (src i) : Int) = m + (fee (src j) : Int)

theorem amount_by_input (same : sharesAgree src) (key : Question) :
    ∃ v, ∀ i, bankFacts src i = key → serves src i v := by
  by_cases seen : ∃ i n, bankFacts src i = key ∧ (src i).difference = some n
  · obtain ⟨i,n,id,e⟩ := seen
    obtain ⟨v,h,eq⟩ := individually src i
    refine ⟨v,?_⟩
    intro j ref
    have common := id.trans ref.symm
    obtain ⟨l,u⟩ := bounds_by_input src i j common
    exact ⟨by rw [← l,← u]; exact h,fun m f => (eq n e).trans (same i j n m common e f)⟩
  by_cases used : ∃ i, bankFacts src i = key
  · obtain ⟨i,id⟩ := used
    obtain ⟨v,h,_⟩ := individually src i
    refine ⟨v,?_⟩
    intro j ref
    obtain ⟨l,u⟩ := bounds_by_input src i j (id.trans ref.symm)
    exact ⟨by rw [← l,← u]; exact h,fun m f => False.elim (seen ⟨j,m,ref,f⟩)⟩
  exact ⟨0,fun j e => False.elim (used ⟨j,e⟩)⟩


end Obligations.Audit.BookFill.Versions
