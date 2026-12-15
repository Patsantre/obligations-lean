import Audit.BookDiagnosisInside
import Audit.BookClaimFrameRows
import Audit.BookBatchSheet
namespace Obligations.Audit.BookDiagnosis.Transfer
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment BookFill BookClaimFrame
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party X T : Type} {V : X → Type}
variable [DecidableEq Id] [DecidableEq Party]
variable (p : ConsecutivePayments Id Party) (out : PostedPayments Id Party)
  (a b other : Nat) (cut : Moment) (day amount : Nat)
  (terms : Terms) (r : Profile) (s : Supply Id Party (bankFields Id Party V) missing)
variable (tag : Assessment (Lawsuits Id Party) Unit → Columns (BookBankGap.Field ⊕ X) → T)
variable (bank : BookBankGap.Case) (delta : Int)
local notation "D" => rest terms s
local notation "R" => refsAt (location p cut day D)
local notation "W" => whole p out a b other cut day amount D
local notation "P" => BookColumns.plan R W
local notation "Scope" => BookChronology.histories (Id := Id) (Party := Party) cut day
set_option quotPrecheck false
local notation "Hit" => ∀ i hm, s (bankRoot i) hm = bankItem bank (some delta) V i
local notation "O" => Full (bankFields Id Party V)
local notation "Sol" => possible R P tag Scope r
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def mark : Paragraph → Option Bool
  | ⟨.security,⟨19,_⟩⟩ => some false
  | ⟨.security,⟨21,_⟩⟩ => some true
  | _ => none

theorem bankAlias (n : Paragraph) (i : Bool) (eq : leader n = bankRoot i) : n = bankRoot i := by
  have check : ParagraphReview.paragraphs.all (fun q => mark (leader q) == mark q) = true := rfl
  have h : mark n = some i := by
    rw [← eq_of_beq (List.all_eq_true.mp check n (ParagraphReview.covers n)),eq]
    cases i <;> rfl
  unfold mark at h
  split at h <;> cases h <;> rfl

variable (old : Supply Id Party (bankFields Id Party V) missing)
local notation "D0" => rest terms old
local notation "R0" => refsAt (location p cut day D0)
local notation "W0" => whole p out a b other cut day amount D0
local notation "P0" => BookColumns.plan R0 W0

theorem change (hit : Hit) (quiet : Documents.isolatedRows old)
    (fixed : outsideBank old s) (group : Group) (y : BookBankGap.Field → Int)
    (bankOk : ∀ i, bankRoot i ∈ group → ∀ xs : Lawsuits Id Party, ∀ o : O,
      BookFill.fits (bankItem bank (some delta) V i) terms xs r (setBank o y))
    (o : O)
    (readyAll : ∀ xs, validAt R0 P0 (stamp cut day xs) r)
    (accepted : ∀ xs j, BookColumns.accepts R0 W0 (stamp cut day xs) r o j) :
    Sol group := by
  apply fromSheet R W tag Scope r (setBank o y)
  rintro z hz ⟨n,⟨⟩⟩ m
  change n ∈ group at m
  have step (xs : Lawsuits Id Party) :
      LocalVariants.validUse (row R (BookColumns.book R W) (n,())) (assess (stamp cut day xs) r) ∧
      BookColumns.accepts R W (stamp cut day xs) r (setBank o y) (n,()) := by
    by_cases bankRow : ∃ i, bankRoot i = leader n
    · obtain ⟨i,e⟩ := bankRow
      have eq := bankAlias n i e.symm
      subst n
      have line := Inside.line p out a b other cut day amount terms r s bank delta hit xs (setBank o y) i
      exact ⟨line.1,line.2.mpr (bankOk i m xs o)⟩
    cases h : selectTag n with
    | some i =>
      rw [← selected n i h]
      have valid := readyAll xs (paragraph i,())
      have acc := (BookSuretyPayment.included p out a b other cut day amount D0 xs r o i).mp (accepted xs _)
      refine ⟨?_,(BookSuretyPayment.included p out a b other cut day amount D xs r (setBank o y) i).mpr acc⟩
      cases i <;> exact valid
    | none =>
      rw [valid_row p out a b other cut day amount terms xs r s n h,
          fit_row p out a b other cut day amount terms xs r s _ n h,← fixed _ _ bankRow]
      have valid := (valid_row p out a b other cut day amount terms xs r old n h).mp (readyAll xs _)
      have acc := (fit_row p out a b other cut day amount terms xs r old o n h).mp (accepted xs _)
      exact ⟨valid,Documents.unchanged _ (quiet _ _) bankRow _ _ _ _ y acc⟩
  rw [show z = stamp cut day z.history from hz]
  exact ⟨BookFill.active ..,step z.history⟩

theorem isolatedChoice (base : O) (i : Bool) :
    ∃ y : BookBankGap.Field → Int, ∀ xs : Lawsuits Id Party, ∀ o : O,
      BookFill.fits (bankItem bank (some delta) V i) terms xs r (setBank o y) := by
  obtain ⟨u,h⟩ := Inside.separate terms r bank delta base i
  refine ⟨bankAt u,?_⟩
  intro xs o
  obtain ⟨x,w,ext⟩ := h xs
  refine ⟨x,w,?_⟩
  cases i <;> exact (bank_line _ _).mpr ((bank_line u _).mp ext)

theorem omit (hit : Hit) (quiet : Documents.isolatedRows old)
    (fixed : outsideBank old s) (group : Group) (missingOne : ¬ Sub Bank.pair group)
    (o : O)
    (readyAll : ∀ xs, validAt R0 P0 (stamp cut day xs) r)
    (accepted : ∀ xs j, BookColumns.accepts R0 W0 (stamp cut day xs) r o j) :
    Sol group := by
  by_cases m : bank20 ∈ group
  · have no : bank22 ∉ group := by
      intro e
      apply missingOne
      intro n mem
      rcases List.mem_cons.mp mem with rfl|mem
      · exact m
      rcases List.mem_cons.mp mem with rfl|mem
      · exact e
      cases mem
    obtain ⟨y,h⟩ := isolatedChoice terms r bank delta o false
    apply change p out a b other cut day amount terms r s tag bank delta old hit quiet fixed group y _ o readyAll accepted
    intro i mem
    cases i
    · exact h
    exact False.elim (no mem)
  obtain ⟨y,h⟩ := isolatedChoice terms r bank delta o true
  apply change p out a b other cut day amount terms r s tag bank delta old hit quiet fixed group y _ o readyAll accepted
  intro i mem
  cases i
  · exact False.elim (m mem)
  exact h

end Obligations.Audit.BookDiagnosis.Transfer
