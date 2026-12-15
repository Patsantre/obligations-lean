import Audit.BookVersionsCatalogSearch
namespace Obligations.Audit.BookFill.Versions
open Consistency Composition BookReadings BookChronology Identity Documents
open ParagraphFields BookPropagation
variable {P I : Type} [DecidableEq P] {r : Profile}

open Origin Sales.Timed Paragraphs ParagraphSources BookSuretyPayment
namespace Catalog
variable (src : I → Source P r) (held : I → Bool)
local notation "Lock" => fun i => held i = true
local notation "Rows" => fun i => row (src i) (held i)

theorem rows_exact (a : ∀ i, anchored (src i)) :
    (∀ i j, compatibleRows ((Rows) i) ((Rows) j)) ↔ courtroom src Lock ∧ banking src := by
  constructor
  · intro h
    constructor
    · intro i j e p q
      exact (h i j).1 ((hearing_eq _ _ _ _ (a i) (a j)).mpr e) _ _
        ((award_eq ..).mpr ⟨p,rfl⟩) ((award_eq ..).mpr ⟨q,rfl⟩)
    intro i j n m e x y
    exact (h i j).2 ((loss_eq ..).mpr e) _ _
      ((amount_eq ..).mpr ⟨n,x,rfl⟩) ((amount_eq ..).mpr ⟨m,y,rfl⟩)
  rintro ⟨court,bank⟩ i j
  constructor
  · intro e x y hx hy
    obtain ⟨fi,rfl⟩ := (award_eq ..).mp hx
    obtain ⟨fj,rfl⟩ := (award_eq ..).mp hy
    exact court i j ((hearing_eq _ _ _ _ (a i) (a j)).mp e) fi fj
  intro e x y hx hy
  obtain ⟨n,hn,rfl⟩ := (amount_eq ..).mp hx
  obtain ⟨m,hm,rfl⟩ := (amount_eq ..).mp hy
  exact bank i j n m ((loss_eq ..).mp e) hn hm

theorem incompatible {x y : Row} {c : Clash} (h : evidence x y c) :
    ¬compatibleRows x y := by
  intro ok
  cases c with
  | award a b => exact h.2.2.2 (ok.1 h.1 a b h.2.1 h.2.2.1)
  | bank a b => exact h.2.2.2 (ok.2 h.1 a b h.2.1 h.2.2.1)

theorem check_exact (data : ready src Lock) (ids : List I) (cover : ∀ i, i ∈ ids) :
    diagnose Rows ids = none ↔ uniform src Lock := by
  rw [Catalog.exact src _ data,← rows_exact src held data.1]
  have h := diagnosis Rows ids
  cases e : diagnose Rows ids with
  | none =>
    rw [e] at h
    exact ⟨fun _ i j => h i (cover i) j (cover j),fun _ => rfl⟩
  | some val =>
    obtain ⟨i,j,c⟩ := val
    rw [e] at h
    exact ⟨fun bad => (Option.noConfusion bad),fun ok => (incompatible h.2.2 (ok i j)).elim⟩

end Catalog

end Obligations.Audit.BookFill.Versions
