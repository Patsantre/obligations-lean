import Audit.BookCoherenceArchive
namespace Obligations.Audit.BookFill.Identity
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
variable {Id Party I : Type} [DecidableEq Id] [DecidableEq Party] {r : Profile}
variable (d : Case Id Party r)
local notation "D" => rest d.terms d.rows
local notation "R" => refsAt (location d.p d.cut d.day D)
local notation "W" => whole d.p d.out d.a d.b d.other d.cut d.day d.amount D
local notation "F" => BookColumns.book R W
local notation "A" => fun xs => assess (stamp d.cut d.day xs) r
set_option maxHeartbeats 1500000
local notation "U" => index R (paragraph Tag.suit,())
local notation "M" => registry R (BookColumns.plan R W) (domain (histories d.cut d.day) r)
local notation "L" => fun xs => lo d.amount (summaryOf d.out d.cut d.day xs)

open BookCoherence
local notation "PlanD" => BookColumns.plan R W
local notation "ScopeD" => histories d.cut d.day

variable {T : Type} (mark : Assessment (Lawsuits Id Party) Unit → (BookSuretyPayment.Key ⊕ d.X) → T)
local notation "Upper" => fun xs => hi d.amount (summaryOf d.out d.cut d.day xs)
local notation "B" => stamp d.cut d.day
local notation "Doc" => docket d.out d.cut d.day d.amount

def docketLink (xs ys : Lawsuits Id Party) :=
  mark ((B) xs) (.inl .surviving) = mark ((B) ys) (.inl .surviving) ∨ (Doc) xs = (Doc) ys

theorem sufficient105 (pass : overlaps (docketLink d mark) L Upper) :
    BookCoherence.uniform R PlanD mark r ScopeD := by
  obtain ⟨n,bounds,keep⟩ := (intervals_exact ..).mpr pass
  obtain ⟨o,base,moves⟩ := shared_sheet d.p d.out d.a d.b d.other d.cut d.day d.amount
    d.terms r d.rows d.ord d.fixed d.good
  refine BookCoherence.join R PlanD mark r ScopeD o d.good.1
    (archiveSheet d n o base) (archive_fit d n o base (fun xs => moves xs _ (bounds xs))) ?_
  rintro b hb c hc (k|s) e
  · have eq : mark b = mark ((B) b.history) := congrArg mark hb
    have eq' : mark c = mark ((B) c.history) := congrArg mark hc
    have hit : mark ((B) b.history) k = mark ((B) c.history) k :=
      (congrFun eq k).symm.trans (Eq.trans e (congrFun eq' k))
    cases k with
    | inr => rfl
    | inl k =>
      cases k <;> first | rfl | exact congrArg some (keep _ _ (.inl hit))
  by_cases suit : U = s
  · subst s
    have same : (Doc) b.history = (Doc) c.history := e
    have amount := keep b.history c.history (.inr same)
    change archived d n o base b.history U = archived d n o base c.history U
    simp only [archived,dif_pos rfl,dif_pos trivial,amount]
  change archived d n o base b.history s = archived d n o base c.history s
  simp only [archived,dif_neg suit]

def byDocket (b : Assessment (Lawsuits Id Party) Unit) :
    (BookSuretyPayment.Key ⊕ d.X) → Option SuretyConsistency.FilingBounds
  | .inl .surviving => some (docket d.out d.cut d.day d.amount b.history).history
  | _ => none

theorem one_archive105 : BookCoherence.uniform R PlanD (byDocket d) r ScopeD := by
  apply sufficient105
  apply (intervals_exact ..).mp
  refine ⟨L,?_,?_⟩
  · intro xs
    exact (BookChronology.range ..).mp (endpoints d.cut d.day d.amount _ (summary_ok d.out d.cut d.day xs).2).1
  intro xs ys link
  have same : ((Doc) xs).history = ((Doc) ys).history := by
    rcases link with e|e
    · exact Option.some.inj e
    exact congrArg Assessment.history e
  exact congrArg (fun a : SuretyConsistency.FilingBounds => min a.collectible a.lower) same

end Obligations.Audit.BookFill.Identity
