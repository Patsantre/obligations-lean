import Audit.BookSparsePair
namespace Obligations.Audit.BookFill.Sparse
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings
open Identity Versions ParagraphFields
set_option maxHeartbeats 800000
variable {I K : Type} {V : K → Type}

open Intake Intake.OriginTrace Intake.OriginTrace.Capital Origin Sales.Timed
open BookSuretyPayment BookChronology
variable {P B : Type} [DecidableEq P] [DecidableEq B]

def protectedBy (P : Type) [DecidableEq P] (rule : PolicyByFacts) (q : Question) :=
  q.q = paragraph .suit ∨
    ∃ (s : Origin.Source P sarbash) (c : Revision s.book) (xs : Lawsuits String P) (j : Paragraph),
      reflects s (byFacts rule) ∧ query (revise s.book c) xs j = q

variable (rule : PolicyByFacts) (g f : Question → Reply)

theorem keep_certificate (src : I → Origin.Source P sarbash)
    (matchesRule : ∀ i, reflects (src i) (byFacts rule))
    (keep : ∀ b, protectedBy P rule b → f b = g b)
    (ok : certifiedBy src g) : certifiedBy src f := by
  obtain ⟨y,e,all⟩ := ok
  let ds := Sales.Timed.revised (books (original src)) (correction src)
  have eq (i : Version (Copy src) P) (xs : Lawsuits String P) (j : Paragraph) :
      f (query (expanded ds i) xs j) = g (query (expanded ds i) xs j) :=
    keep _ (.inr ⟨src i.1.1,i.1.2,xs,j,matchesRule _,rfl⟩)
  refine ⟨y,fun i j => (eq i i.2 j).trans (e i j),?_⟩
  intro a v
  obtain ⟨w,ans⟩ := all a v
  refine ⟨w,fun i j => ?_⟩
  rw [eq i (a.history i) j]
  exact ans i j

theorem preserve {D : Type _} {fs : D → Desk.Form P B} {held : D → Bool}
    (h : Atlas.complete fs held rule g) (ok : sound f)
    (keep : ∀ b, protectedBy P rule b → f b = g b) :
    Atlas.complete fs held rule f := by
  obtain ⟨ts,next,_,record,all,prior,_⟩ := h
  have cert (M : Type) (use : M → D ⊕ Versions.Catalog.OpenFile P sarbash) :=
    keep_certificate rule g f (next ∘ use) (fun i => (record (use i)).2.2) keep (all M use).2
  refine ⟨ts,next,ok,record,fun M use => ⟨(all M use).1,cert M use⟩,?_,
    fun i c => Atlas.both _ ok _ _⟩
  intro M ix J atFile xs
  obtain ⟨target,sixG⟩ := prior M ix J atFile xs
  obtain ⟨money,hit⟩ := (six_exact ..).mp sixG
  exact ⟨target,(six_exact ..).mpr ⟨(cash_exact ..).mpr
    ⟨cert M (Sum.inl ∘ ix),((cash_exact ..).mp money).2⟩,
    fun j => (keep (OriginTrace.issue (requestsAt (next ∘ Sum.inl ∘ ix) (hearings atFile xs (next ∘ Sum.inl ∘ ix)) j)) (.inl rfl)).trans (hit j)⟩⟩

end Obligations.Audit.BookFill.Sparse
