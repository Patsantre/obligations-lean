import Audit.BookSpectrumLedger
namespace Obligations.Audit.BookSpectrum
open BookFill BookCoupled
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party X : Type} {V : X → Type}
variable [DecidableEq Id] [DecidableEq Party]
variable (p : ConsecutivePayments Id Party) (out : PostedPayments Id Party)
  (a b other : Nat) (cut : Moment) (day amount : Nat)
  (terms : Terms) (r : Profile) (s : Supply Id Party V missing)
local notation "D" => rest terms s
local notation "R" => refsAt (location p cut day D)
local notation "W" => BookSuretyPayment.whole p out a b other cut day amount D
local notation "F" => BookColumns.book R W
local notation "U" => index R (paragraph Tag.suit,())
local notation "AtD" => fun xs => assess (stamp cut day xs) r
set_option maxHeartbeats 3000000
local notation "G" => works R (BookColumns.plan R W) (BookChronology.histories cut day) r
local notation "B" => fun xs n => lo amount (summaryOf out cut day xs) ≤ n ∧ n ≤ hi amount (summaryOf out cut day xs)
set_option maxRecDepth 8192
local notation "P" => BookColumns.plan R W
local notation "B₀" => stamp cut day ([] : Lawsuits Id Party)


open ParagraphFields BookCoherence
local notation "Keys" => BookSuretyPayment.Key ⊕ X
local notation "Mark" => BookBasis.docketMark (X := X) out cut day amount
local notation "Hist" => Lawsuits Id Party
local notation "At" => stamp cut day
local notation "Sig" => fun xs : Hist => Assessment.history (docket out cut day amount xs)
local notation "Inputs" => fun j xs => inputs R F ((AtD) xs) j

local notation "Rule" => BookCoupled.permits p out a b other cut day amount terms s
set_option quotPrecheck false
local notation "Valid" => (∀ u, BookChronology.histories cut day u → validAt R P u r)
local notation "Archive" => BookBasis.archive p out a b other cut day amount terms r s
local notation "Worlds" => World R P (Option SuretyConsistency.FilingBounds)

local notation "Read" => BookCoupled.read p out a b other cut day amount terms r s
local notation "Scope" => @BookChronology.histories Id Party cut day
local notation "Sheet" => fun w xs => atHistory R P (Mark) r ((At) xs) w
local notation "OK" => fun w => ∀ u, (Scope) u → ∀ i, answers R P (Mark) r u i w
local notation "Pairs" => (Keys) × Option SuretyConsistency.FilingBounds

local notation "Cells" => fun k : BookCoherence.Key R P (Option SuretyConsistency.FilingBounds) =>
  IdentityCompact.Cell R F (Sigma.fst k)

def watch (ks : List (Keys)) : List (Pairs) := ks.map fun k => (k,(Mark) B₀ k)
local notation "Select" => watch (X := X) out cut day amount

theorem read_eq (ks : List (Keys)) (w y : Worlds)
    (e : BookSpectrum.agrees R P ((Select) ks) w y) :
    same ks ((Read) w []) ((Read) y []) := by
  intro k m
  exact e _ (List.mem_map.mpr ⟨(k,(Mark) B₀ k),List.mem_map.mpr ⟨k,m,rfl⟩,rfl⟩)

def exactTable (ks : List (Keys)) (ps : List (Report _ (Cells))) :=
  ∀ w, attainable R P (Mark) r (Scope) ((Select) ks) w ↔
    BookSpectrum.permits (((Select) ks).map (address R P)) ps w

theorem exists_table (ks : List (Keys)) (v : Valid) :
    ∃ ps, exactTable p out a b other cut day amount terms r s ks ps :=
  BookSpectrum.patterns R P (Mark) r (Scope) v ((Select) ks)

def bases (ps : List (Report _ (Cells))) (seed : Worlds) : List (Full V) :=
  ps.map (fun f => (Read) (BookProjection.fill f seed) [])

theorem finite_bases (ks : List (Keys)) (ps : List (Report _ (Cells)))
    (v : Valid) (seed : Worlds)
    (support : tracks p out a b other cut day amount terms r s ks)
    (e : exactTable p out a b other cut day amount terms r s ks ps) :
    ((Archive) ↔ ps ≠ []) ∧
    ∀ o ∈ bases p out a b other cut day amount terms r s ps seed,
      coordinated (Sig) (Inputs) ((Rule) o) := by
  have good (f) (m : f ∈ ps) :
      attainable R P (Mark) r (Scope) ((Select) ks) (BookProjection.fill f seed) :=
    (e _).mpr ⟨f,m,fun k _ => BookProjection.extends_fill f seed k⟩
  constructor
  · constructor
    · rintro ⟨_,w,h⟩ empty
      obtain ⟨f,m,_⟩ := (e w).mp ⟨w,fun _ _ => rfl,h⟩
      rw [empty] at m
      cases m
    intro ne
    have ex : ∃ f, f ∈ ps := by
      cases ps with
      | nil => exact False.elim (ne rfl)
      | cons f _ => exact ⟨f,.head _⟩
    obtain ⟨f,m⟩ := ex
    obtain ⟨w,_,g⟩ := good f m
    exact ⟨v,w,g⟩
  intro o m
  obtain ⟨f,b₀,rfl⟩ := List.mem_map.mp m
  obtain ⟨w,a₀,h⟩ := good f b₀
  exact from_world _ _ _ _ _ _ _ _ _ _ _ ks support w h _
    (read_eq _ _ _ _ _ _ _ _ _ _ _ ks _ _ a₀)

end Obligations.Audit.BookSpectrum
