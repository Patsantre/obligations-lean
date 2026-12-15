import Audit.BookFillFinalAlias
namespace Obligations.Audit.BookFill
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings
open Surety (Moment)
open BookExit hiding t
variable {P : Type} [DecidableEq P]
variable (f : Finale P) (t : BookReadings.Terms) (r : Profile)
local notation "A" => f.account
local notation "N" => f.notice
local notation "B" => f.book
local notation "D" => f.date
local notation "V" => f.provider
local notation "E" => f.vote
open BookSuretyPayment BookChronology
variable {K : Type} [DecidableEq K] (grp : Block K)
local notation "W" => grp.fields String P (FinalValue f)
variable (files : Lawsuits String P)

def finalColumn (i : FinalKey) : Columns (BookBankGap.Field ⊕ (K ⊕ FinalKey)) :=
  freeColumn (.inr (.inr i))

def finalLine (i : FinalKey) (v : (finalCell P i).Outcome) : Sheet W
  | .inr (some (.inr (some (some (some (some (.inr (.inr (.inr (.inr k)))))))))) =>
    if h : i = k then some (h ▸ finalView f i v) else none
  | _ => none

def finalItem (i : FinalKey) : Item String P W (finalRoot i) :=
  ⟨finalCut f i,finalKnown f i,finalArgs P i,fun _ => finalFacts f i,finalLine f grp i⟩

theorem final_ready (valid : finalValid f t r) (i : FinalKey) :
    ready (finalItem f grp i) t files r := by
  refine ⟨valid i,?_⟩
  intro x y a b _
  have eq := final_same f t r valid i a b
  change finalLine f grp i x = finalLine f grp i y
  funext k
  unfold finalLine
  rw [eq]

theorem final_fit (x : FinalAnswers P) (sol : finalSolved f t r x)
    (o : Full W) (read : ∀ i, o (finalColumn i) = finalReport f x i)
    (i : FinalKey) : fits (finalItem f grp i) t files r o := by
  refine ⟨x i,sol i,?_⟩
  change ParagraphFields.extendsReport o (finalLine f grp i (x i))
  rintro (j | (_ | (l | (_ | (_ | (_ | (_ | (a | (c | (b | (k | z))))))))))) w e
  all_goals simp [finalLine] at e
  by_cases eq : i = z
  · subst z
    simp at e
    exact (read i).trans e
  simp [eq] at e

structure LastGroup : Prop where
  inside : ∀ i, grp.remaining (finalRoot i)
  covers : ∀ j, grp.remaining j → j ∈ roots → ∃ i, finalRoot i = j

theorem till_last {bill : BookDeposit.Ledger P} (w : GroupFile bill)
    {Bank : Type} [DecidableEq Bank] (till : Till P Bank) : LastGroup (tillBundle w till) :=
  ⟨fun i => (tillLeft_exact w till _).mp (final_left i),
    fun j need => last_rows j ((tillLeft_exact w till _).mpr need)⟩

/-- Только позиции без самостоятельного источника. При чтении плана
каждая из них обращается к своей головной записи через leader. -/
noncomputable def unusedAliases (last : LastGroup grp) :
    Supply String P W (outside grp.remaining finalRoot) := by
  intro j h
  have unused : j ∉ roots := fun hit => h.2 (last.covers j h.1 hit)
  have ex := ChargeTests.alias_facts f j unused
  exact ⟨⟨0,0⟩,⟨0,0⟩,Classical.choose ex,fun _ => Classical.choice (Classical.choose_spec ex),
    fun _ _ => none⟩

noncomputable def closeRows (last : LastGroup grp) : Supply String P W grp.remaining :=
  insertGroup finalRoot (finalItem f grp) (unusedAliases f grp last)

theorem close_all (last : LastGroup grp) (valid : finalValid f t r)
    (x : FinalAnswers P) (sol : finalSolved f t r x)
    (o : Full W) (read : ∀ i, o (finalColumn i) = finalReport f x i) :
    allReady t files r (closeRows f grp last) ∧ allFit t files r (closeRows f grp last) o := by
  have both (j : Paragraph) (need : grp.remaining j) (root : j ∈ roots) :
      ready (closeRows f grp last j need) t files r ∧ fits (closeRows f grp last j need) t files r o := by
    obtain ⟨i,rfl⟩ := last.covers j need root
    unfold closeRows
    rw [inserted finalRoot _ _ final_distinct]
    exact ⟨final_ready f t r grp files valid i,final_fit f t r grp files x sol o read i⟩
  exact ⟨fun j h m => (both j h m).1,fun j h m => (both j h m).2⟩

end Obligations.Audit.BookFill
