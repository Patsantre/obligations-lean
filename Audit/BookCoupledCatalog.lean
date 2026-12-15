import Audit.BookCoupledBase
namespace Obligations.Audit.BookCoupled
open BookFill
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
local notation "W" => whole p out a b other cut day amount D
local notation "F" => BookColumns.book R W
local notation "U" => index R (paragraph Tag.suit,())
local notation "AtD" => fun xs => assess (stamp cut day xs) r
set_option maxHeartbeats 3000000
local notation "G" => works R (BookColumns.plan R W) (histories cut day) r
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

local notation "Rule" => permits p out a b other cut day amount terms s
set_option quotPrecheck false
local notation "Valid" => (∀ u, histories cut day u → validAt R P u r)
local notation "Archive" => BookBasis.archive p out a b other cut day amount terms r s
local notation "Worlds" => World R P (Option SuretyConsistency.FilingBounds)

open BookBasis
local notation "Rows" => Paragraph → List (Report (Keys) (Value V))

def candidates (rs : Rows) (eqV : Equality V) (ks : List (Keys)) (base : Full V) :=
  (@search _ _ eqV.test ks (table rs)).map (fun gs => combineRows gs base)

theorem transfer (rs : Rows) (eqV : Equality V) (ks : List (Keys))
    (enough : covered rs ks) (base o : Full V) (gs : List (Report (Keys) (Value V)))
    (hit : gs ∈ @search _ _ eqV.test ks (table rs)) (m n : Nat)
    (ext : ∀ f ∈ gs, extendsReport (setSurviving o m) f)
    (g : Report (Keys) (Value V)) (read : extendsReport (setSurviving o n) g)
    (cov : ∀ k v, g k = some v → k ≠ .inl .surviving → visible rs k ∨ base k = v) :
    extendsReport (setSurviving (combineRows gs base) n) g := by
  intro k v e
  have old := read k v e
  by_cases same : k = .inl .surviving
  · subst k; exact old
  have off (u : Full V) (l : Nat) : setSurviving u l k = u k := by
    cases k with
    | inr => rfl
    | inl i => cases i <;> first | rfl | exact False.elim (same rfl)
  rw [off] at old ⊢
  have p₀ := from_table rs eqV ks enough base _ gs hit ext k
  rw [off] at p₀
  by_cases pin : visible rs k
  · exact (p₀.1 pin).trans old
  rcases p₀.2 pin with a₀|a₀
  · exact a₀.trans ((cov k v e same).resolve_left pin)
  exact a₀.trans old

theorem catalog105 (rs : Rows) (exactRows : lists R W B₀ r rs)
    (eqV : Equality V) (ks : List (Keys)) (enough : covered rs ks)
    (base : Full V) (cov : coversShared p out a b other cut day amount terms r s rs base) :
    (Archive) ↔ (Valid) ∧ ∃ o ∈ candidates rs eqV ks base,
      samples (Sig) (Inputs) ((Rule) o) amount := by
  constructor
  · intro h
    obtain ⟨o,n,ans,keep,repeatable,fit⟩ := unpack _ _ _ _ _ _ _ _ _ _ _ h
    have good := (common105 p out a b other cut day amount terms r s o [] (n [])).mp
      (fun j => ⟨_,fit [] j⟩)
    obtain ⟨gs,hit,ext⟩ := (@common_exact _ _ _ _ _ R W B₀ r eqV.test
      (fun q => BookFill.active p out a b other cut day amount terms s q B₀)
      rs exactRows ks enough _).mp good
    let z := combineRows gs base
    refine ⟨h.1,z,List.mem_map.mpr ⟨gs,hit,rfl⟩,?_⟩
    apply (limited _ _ _ amount (report_rigid p out a b other cut day amount terms s z)
      (cap105 p out a b other cut day amount terms r s z)).mp
    refine ⟨n,ans,keep,repeatable,?_⟩
    intro xs j
    have f := fit xs j
    exact ⟨f.1,transfer rs eqV ks enough base o gs hit (n []) (n xs) ext _ f.2
      (cov xs j (ans j xs) f.1)⟩
  rintro ⟨v,o,_,a₀⟩
  exact (bounded105 ..).mpr ⟨v,o,a₀⟩

end Obligations.Audit.BookCoupled
