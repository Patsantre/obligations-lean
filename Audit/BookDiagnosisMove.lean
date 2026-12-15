import Audit.BookDiagnosisFiling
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

def within (f : FilingBounds → Nat) :=
  ∀ zs : Lawsuits Id Party, lo amount (summaryOf out cut day zs) ≤ f ((Sig) zs) ∧
    f ((Sig) zs) ≤ hi amount (summaryOf out cut day zs)

theorem low : within out cut day amount (fun d => min d.collectible d.lower) := by
  intro zs
  exact (BookChronology.range ..).mp (endpoints cut day amount _ (summary_ok out cut day zs).2).1

theorem high : within out cut day amount (fun d => min d.collectible (d.upper + d.concurrent)) := by
  intro zs
  exact (BookChronology.range ..).mp (endpoints cut day amount _ (summary_ok out cut day zs).2).2

theorem rowMove (stat : staticRows s) (o : Full V) (f : FilingBounds → Nat)
    (bounds : within out cut day amount f) (i : Paragraph × Unit)
    (accepted : BookColumns.accepts R W ((At) xs) r o i) :
    answers R P (Mark) r ((At) ys) i ((New) ((Old) o) f) := by
  intro _
  have acc := accepted (BookFill.active p out a b other cut day amount terms s i.1 _)
  suffices ∀ j : Slot R, (∃ x, options R W o j (inputs R F (assess ((At) xs) r) j) x) →
      ∃ x, atHistory R P (Mark) r ((At) ys) ((New) ((Old) o) f) (.inr j) = some x ∧
        Witness (localAt R F j).model (inputs R F (assess ((At) ys) r) j) x ∧
        ParagraphFields.extendsReport ((Read) ((New) ((Old) o) f) ys) (((W).source j).report x)
      from this (index R i) acc
  intro j opt
  by_cases eq : j = U
  · subst j
    obtain ⟨x,_,old⟩ := opt
    refine ⟨_,suit_patch p out a b other cut day amount terms r s f _ ys,
      (BookChronology.range ..).mpr (bounds ys),?_⟩
    rw [read_patch]
    rintro (k|k) y hit
    · cases k <;> first | (cases hit <;> rfl) | exact old (.inl .credit) _ hit
    cases hit
  have expl : explains R F (assess ((At) xs) r) o j opt.choose := by
    refine ⟨opt.choose_spec.1,?_⟩
    intro l e _
    subst j
    exact opt.choose_spec.2
  have moved := move_explanation p out a b other cut day amount terms r s stat o (f ((Sig) ys))
    xs ys j eq opt.choose expl
  have same : inputs R F (assess ((At) []) r) j = inputs R F (assess ((At) xs) r) j := by
    unfold inputs
    rw [(source_stable p out a b other cut day amount terms s stat j eq).1 (assess ((At) []) r).history xs]
    rfl
  refine ⟨opt.choose,?_,moved.1,?_⟩
  · refine (other_patch p out a b other cut day amount terms r s f ((Old) o) ys j eq).trans ?_
    change (Old) o ⟨.inr j,inputs R F (assess ((At) []) r) j⟩ = _
    rw [same]
    simp only [fixedSheet,dif_pos opt]
  · rw [read_patch]
    obtain ⟨_,l,e⟩ := j
    subst_vars
    exact moved.2 l rfl (BookFill.active p out a b other cut day amount terms s l.1 _)

theorem extendGroup (ord : b ≤ a) (stat : staticRows s) (o : Full V)
    (fit : localFit p out a b other cut day amount terms r s xs g o)
    (f : FilingBounds → Nat) (bounds : within out cut day amount f) :
    ∃ w : Worlds, (∀ q : Subtype Scope × (Paragraph × Unit), q.2.1 ∈ g →
      condition R P (Mark) Scope r q w) ∧
      ∀ zs : Lawsuits Id Party, (Read) w zs = setSurviving o (f ((Sig) zs)) := by
  refine ⟨(New) ((Old) o) f,?_,fun zs => read_patch p out a b other cut day amount terms r s f _ zs⟩
  rintro ⟨⟨z,hz⟩,n,⟨⟩⟩ mem
  obtain ⟨v,ok⟩ := fit (n,()) mem
  change condition R P (Mark) Scope r (⟨z,hz⟩,(n,())) _
  unfold condition
  dsimp only
  rw [show z = (At) z.history from hz]
  exact ⟨BookFill.active p out a b other cut day amount terms s n _,validMove p out a b other cut day amount terms r s xs z.history ord stat n v,
    rowMove p out a b other cut day amount terms r s xs z.history stat o f bounds _ ok⟩
end Obligations.Audit.BookDiagnosis.Filing
