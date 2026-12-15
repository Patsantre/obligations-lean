import Audit.BookDiagnosisGroups
import Audit.BookEffectiveExtend
namespace Obligations.Audit.BookDiagnosis.Filing
open BookFill
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
open SuretyConsistency (FilingBounds)
open BookCoherence (World answers atHistory)
open BookEffective (patch read_patch suit_patch other_patch)
variable {Id Party X : Type} {V : X → Type}
variable [DecidableEq Id] [DecidableEq Party]
variable (p : ConsecutivePayments Id Party) (out : PostedPayments Id Party)
  (a b other : Nat) (cut : Moment) (day amount : Nat)
  (terms : Terms) (r : Profile) (s : Supply Id Party V missing)
local notation "D" => rest terms s
local notation "R" => refsAt (location p cut day D)
local notation "W" => whole p out a b other cut day amount D
local notation "F" => BookColumns.book R W
local notation "P" => BookColumns.plan R W
local notation "U" => index R (paragraph Tag.suit,())
local notation "Mark" => BookBasis.docketMark (X := X) out cut day amount
local notation "Scope" => @BookChronology.histories Id Party cut day
local notation "Hist" => Lawsuits Id Party
local notation "At" => stamp cut day
local notation "Read" => BookCoupled.read p out a b other cut day amount terms r s
local notation "Sig" => fun xs : Hist => Assessment.history (docket out cut day amount xs)
local notation "Worlds" => World R P (Option FilingBounds)
local notation "Sol" => BookDiagnosis.possible R P (Mark) Scope r
local notation "Try" => trial R P (Mark) Scope
local notation "Old" => fixedSheet (T := Option FilingBounds) R W
local notation "New" => patch p out a b other cut day amount terms r s
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
variable (xs ys : Lawsuits Id Party) (g : Group)

def localFit (o : Full V) :=
  ∀ i : Paragraph × Unit, i.1 ∈ g →
    LocalVariants.validUse (row R F i) (assess ((At) xs) r) ∧
    BookColumns.accepts R W ((At) xs) r o i

theorem trial_iff :
    Try (Inside.docket cut day xs) r g ↔
      ∃ o : Full V, localFit p out a b other cut day amount terms r s xs g o := by
  constructor
  · rintro ⟨w,h⟩
    refine ⟨(Read) w xs,?_⟩
    rintro ⟨n,⟨⟩⟩ m
    have ok := h _ (Inside.covers cut day xs n) m
    exact ⟨ok.2.1,toSheet R W (Mark) r _ w _ ok.2.2⟩
  · rintro ⟨o,h⟩
    refine ⟨(Old) o,?_⟩
    intro q m mem
    obtain ⟨n,_,rfl⟩ := List.mem_map.mp m
    have on := BookFill.active p out a b other cut day amount terms s n ((At) xs)
    obtain ⟨v,acc⟩ := h (n,()) mem
    have opt : ∃ x, options R W o (index R (n,())) (inputs R F (assess ((At) xs) r) (index R (n,()))) x := acc on
    refine ⟨on,v,fun _ => ⟨opt.choose,?_,opt.choose_spec.1,opt.choose_spec.2⟩⟩
    simp only [BookCoherence.atHistory,BookCoherence.label,fixedSheet,dif_pos opt]

theorem validMove (ord : b ≤ a) (stat : staticRows s) (n : Paragraph)
    (v : LocalVariants.validUse (row R F (n,())) (assess ((At) xs) r)) :
    LocalVariants.validUse (row R F (n,())) (assess ((At) ys) r) := by
  cases h : selectTag n with
  | some i =>
    rw [← selected n i h]
    exact valid_included p out a b other cut day amount D ys r ord i
  | none =>
    have eq := (stat (leader n) (alias n h)).1 ys xs
    rw [valid_row p out a b other cut day amount terms ys r s n h]
    rw [valid_row p out a b other cut day amount terms xs r s n h] at v
    unfold ready BookFill.input at v ⊢
    rw [eq]
    exact v
end Obligations.Audit.BookDiagnosis.Filing
