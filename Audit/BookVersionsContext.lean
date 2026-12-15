import Audit.BookIntakeBankBoundary
namespace Obligations.Audit.BookFill.Versions
open Consistency Composition BookReadings BookChronology Identity Documents
open ParagraphFields BookPropagation
variable {P I : Type} [DecidableEq P] {r : Profile}

open Origin Sales.Timed Paragraphs ParagraphSources BookSuretyPayment

inductive Context where
  | plain
  | award (x : Option Nat)
  | allocation (x : Nat)

local instance : DecidableEq Chapter := by
  intro a b; cases a <;> cases b <;> first | exact isTrue rfl | exact isFalse (by intro h; cases h)

local instance : DecidableEq Paragraph := by
  rintro ⟨c,i⟩ ⟨d,j⟩
  by_cases same : c = d
  · subst d
    by_cases num : i = j
    · subst j; exact isTrue rfl
    exact isFalse (by intro eq; cases eq; exact num rfl)
  exact isFalse (by intro eq; cases eq; exact same rfl)

def contextOf (rule : PolicyByFacts) (q : Question) : Context :=
  if q.q = relief then .award (rule.court q)
  else if q.q = bank20 then .allocation (rule.bank q)
  else .plain

variable (left right : PolicyByFacts) (s t : Source P r)
local notation "R" => byFacts (P := P) left
local notation "T" => byFacts (P := P) right

theorem contextual_pick (hs : reflects s R) (ht : reflects t T) (k : Topic)
    (ctx : contextOf left (query s.book [] (topic k)) = contextOf right (query t.book [] (topic k)))
    (e : query s.book [] (topic k) = query t.book [] (topic k)) :
    fromChoice (docs s) (pick s R) k = fromChoice (docs t) (pick t T) k := by
  let pair := fun b : Bool => if b then t else s
  cases k with
  | penalty =>
    have eq : left.court (query s.book [] relief) = right.court (query t.book [] relief) := by
      change Context.award (left.court (query s.book [] relief)) = Context.award (right.court (query t.book [] relief)) at ctx
      exact Context.award.inj ctx
    exact hs.1.trans (eq.trans ht.1.symm)
  | liability =>
    have f : fee s = fee t := fee_by_input pair false true e
    exact congrArg (fun n => (n,n)) f
  | distribution =>
    change query s.book [] bank20 = query t.book [] bank20 at e
    have eq : left.bank (query s.book [] bank20) = right.bank (query t.book [] bank20) := by
      change Context.allocation (left.bank (query s.book [] bank20)) = Context.allocation (right.bank (query t.book [] bank20)) at ctx
      exact Context.allocation.inj ctx
    have same : share s R = share t T := by
      obtain ⟨l,u⟩ := bounds_by_input pair false true e
      change BookBankGap.lo (docs s).bank = BookBankGap.lo (docs t).bank at l
      change BookBankGap.hi (docs s).bank = BookBankGap.hi (docs t).bank at u
      simp only [share,byFacts,bankRef,l,u,eq]
    rw [s.describes.source,t.describes.source] at e
    have inj (a b : Assessment GuaranteeLossConsistency.History Unit)
        (eq : (⟨bank20,PUnit.unit,a⟩ : Question) = ⟨bank20,PUnit.unit,b⟩) : a = b := by
      injection eq
    have loss : (docs s).bank.loss = (docs t).bank.loss :=
      congrArg Assessment.history (inj _ _ e)
    change BookBankGap.distribute (docs s).bank (share s R) =
      BookBankGap.distribute (docs t).bank (share t T)
    unfold BookBankGap.distribute
    rw [loss,same]

end Obligations.Audit.BookFill.Versions
