import Audit.BookVersionsLawTest
namespace Obligations.Audit.BookFill.Versions
open Consistency Composition BookReadings BookChronology Identity Documents
open ParagraphFields BookPropagation
variable {P I : Type} [DecidableEq P] {r : Profile}

open Origin Sales.Timed Paragraphs ParagraphSources BookSuretyPayment

structure PolicyByFacts where
  court : Question → Option Nat
  bank : Question → Nat

def byFacts (rule : PolicyByFacts) : Register P :=
  ⟨fun k => rule.court k.2,fun k => rule.bank k.2⟩

variable (rule : PolicyByFacts) (s t : Source P r)
local notation "R" => byFacts (P := P) rule

theorem same_pick (hs : reflects s R) (ht : reflects t R) (k : Topic)
    (e : query s.book [] (topic k) = query t.book [] (topic k)) :
    fromChoice (docs s) (pick s R) k = fromChoice (docs t) (pick t R) k := by
  let pair := fun b : Bool => if b then t else s
  cases k with
  | penalty =>
    exact hs.1.trans ((congrArg rule.court e).trans ht.1.symm)
  | liability =>
    have f : fee s = fee t := fee_by_input pair false true e
    exact congrArg (fun n => (n,n)) f
  | distribution =>
    change query s.book [] bank20 = query t.book [] bank20 at e
    have same : share s R = share t R := by
      obtain ⟨l,u⟩ := bounds_by_input pair false true e
      change BookBankGap.lo (docs s).bank = BookBankGap.lo (docs t).bank at l
      change BookBankGap.hi (docs s).bank = BookBankGap.hi (docs t).bank at u
      simp only [share,byFacts,bankRef,l,u,e]
    rw [s.describes.source,t.describes.source] at e
    have inj (a b : Assessment GuaranteeLossConsistency.History Unit)
        (eq : (⟨bank20,PUnit.unit,a⟩ : Question) = ⟨bank20,PUnit.unit,b⟩) : a = b := by
      injection eq
    have loss : (docs s).bank.loss = (docs t).bank.loss :=
      congrArg Assessment.history (inj _ _ e)
    change BookBankGap.distribute (docs s).bank (share s R) =
      BookBankGap.distribute (docs t).bank (share t R)
    unfold BookBankGap.distribute
    rw [loss,same]

end Obligations.Audit.BookFill.Versions
