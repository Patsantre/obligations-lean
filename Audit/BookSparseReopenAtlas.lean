import Audit.BookSparseReopen
namespace Obligations.Audit.BookFill.Sparse
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings
open Identity Versions ParagraphFields
set_option maxHeartbeats 800000
variable {I K : Type} {V : K → Type}
namespace Revision
variable (rows : I → Entry K V) (required : Question → Prop) (base : Question → Reply)
local notation "Q" => fun i => Entry.ask (rows i)
open BookSuretyPayment Intake Intake.OriginTrace Intake.OriginTrace.Capital
variable (P B : Type) [DecidableEq P] [DecidableEq B] (k : Desk.Register)
    (rule : PolicyByFacts) (prev : Selection)


variable {T : Type} (ps : I → Fragment K V T sarbash)
local notation "Old" => changeLaw prev base

theorem shifted (g : Question → Reply) (law : sound g)
    (prior : ∀ q, ¬Valid q → g q = Old q)
    (keep : ∀ q, flexibleLocks P rule q → g q = Old q) :
    ∀ q, protectedBy P rule q → g q = changeLaw (proposed prev g) base q := by
  rintro ⟨j,a,u⟩ fixed
  by_cases e : j = paragraph .suit
  · subst j
    cases a
    exact (proposed_exact base prev g law prior u).trans (changed_issue ..).symm
  have ne : (⟨j,a,u⟩ : Question).q ≠ paragraph .suit := e
  rw [keep _ ⟨fixed,ne⟩]
  simp only [changeLaw,dif_neg ne]

def revised :=
  ∃ g o, Atlas.serves P B k rule g ∧ runs ps g o ∧
    (∀ q, flexibleLocks P rule q → saved Old g q) ∧
    (∀ q, required q → saved Old g q) ∧ minimalChange (entries ps) Old g ∧
    ∀ q, g q ≠ Old q →
      (∃ ids qs, explanation (entries ps) Old g q ids qs) ∧
      ∃ i j, ((entries ps i).ask = q ∨ (entries ps j).ask = q) ∧ clash (entries ps) Old g q i j

theorem reopen (all : ∀ p, Atlas.serves P B k rule (changeLaw p base)) :
    revised required base P B k rule prev ps ↔
      unified (entries ps) (lock (flexibleLocks P rule) required) Old := by
  constructor
  · rintro ⟨g,o,⟨_,_,safe,_⟩,run,keep,extra,_⟩
    exact (joined_exact ..).mp ⟨g,o,safe,fun q h => h.elim (keep q) (extra q),run⟩
  intro good
  have ok : sound Old := by obtain ⟨_,_,a,_⟩ := all prev; exact a
  obtain ⟨g,o,safe,keep,allRows,best⟩ := optimal _ _ _ ok good
  have fixed (q) (h : flexibleLocks P rule q) : g q = Old q := keep q (.inl h)
  have old := unchanged_invalid _ _ _ ok safe allRows best
  have cert := preserve _ _ _ (all (proposed prev g)) safe (shifted base P rule prev _ safe old fixed)
  refine ⟨g,o,cert,?_,fixed,fun q h => keep q (.inr h),best,fun q ne =>
    ⟨explain _ _ _ q ok safe allRows best ne,(direct _ _ _ _ ok safe allRows best).mp ne⟩⟩
  intro i b hb
  exact (explain_exact _ _ _ _ hb).mpr fun j on => allRows ⟨i,⟨b,hb⟩,j,on⟩
end Revision
end Obligations.Audit.BookFill.Sparse
