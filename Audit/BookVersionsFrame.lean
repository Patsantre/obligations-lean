import Audit.BookVersionsDomains
namespace Obligations.Audit.BookFill.Versions
open Consistency Composition BookReadings BookChronology Identity Documents
open ParagraphFields BookPropagation
variable {P I : Type} [DecidableEq P] {r : Profile}

open Origin Events CourtAwardRange

structure Preserved (s t : Source P r) : Prop where
  court : t.court = s.court
  ref : courtRef t = courtRef s
  bank : t.bank = s.bank
  observed : t.difference = s.difference
  payments : t.book.p = s.book.p
  posted : t.book.out = s.book.out
  other : t.book.other = s.book.other
  date : t.book.cut = s.book.cut
  day : t.book.day = s.book.day
  amount : t.book.amount = s.book.amount
  terms : t.book.terms = s.book.terms

theorem unchanged_frame (s : Source P r) : Preserved s s :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem bank_frame {s t : Source P r} (h : Preserved s t) : bankRef t = bankRef s := by
  apply Prod.ext
  · exact congrArg bankKey h.bank
  change query t.book [] bank20 = query s.book [] bank20
  rw [t.describes.source,s.describes.source]
  dsimp only
  rw [h.bank]

variable (src : I → Source P r) (fixed : I → Prop)

variable (next : I → Source P r)

theorem parts_frame (h : ∀ i, Preserved (src i) (next i)) :
    sameParts next ↔ sameParts src := by
  have key (i) : question next i = question src i := bank_frame (h i)
  have f (i) : fee (next i) = fee (src i) := congrArg (fun b => b.award.grossLiability) (h i).bank
  have d (i) := (h i).observed
  simp only [sameParts,key,f,d]

theorem court_frame (h : ∀ i, Preserved (src i) (next i)) :
    penalties next ↔ ∀ i j, courtRef (src i) = courtRef (src j) →
      (next i).penalty = (next j).penalty := by
  have eq (i j) : linkedTopic (books next) (ties next) i j .penalty ↔
      courtRef (src i) = courtRef (src j) := by
    rw [← (h i).ref,← (h j).ref,courtRef,courtRef,Prod.mk.injEq]
    exact Iff.rfl
  simp only [penalties,eq]

end Obligations.Audit.BookFill.Versions
