import Audit.BookVersionsCatalogReject
namespace Obligations.Audit.BookFill.Versions
open Consistency Composition BookReadings BookChronology Identity Documents
open ParagraphFields BookPropagation
variable {P I : Type} [DecidableEq P] {r : Profile}

open Origin Sales.Timed Paragraphs ParagraphSources BookSuretyPayment
namespace Catalog
variable {D : Type _} (src : D → Source P r) (lock : D → Prop)

abbrev OpenFile (P : Type) [DecidableEq P] (r : Profile) :=
  {s : Source P r // provisionalSource s}

def addOpen : D ⊕ OpenFile P r → Source P r
  | .inl i => src i
  | .inr s => s.val

def retainLocks : D ⊕ OpenFile P r → Prop
  | .inl i => lock i
  | .inr _ => False

local notation "A" => addOpen src
local notation "L" => retainLocks (P := P) (r := r) lock

theorem extended_ready (data : ready src lock) : ready A L := by
  constructor
  · rintro (i|s)
    · exact data.1 i
    exact s.property.1
  rintro (i|s) h
  · exact data.2 i h
  exact s.property.2.1

theorem never_frozen (s : OpenFile P r) : ¬frozen A L (.inr s) :=
  fun h => h.elim id (fun e => e s.property.2.2.1)

theorem extend_court (ok : courtroom src lock) : courtroom A L := by
  rintro (i|s) (j|t) e a b
  · exact ok i j e a b
  · exact (never_frozen src lock t b).elim
  · exact (never_frozen src lock s a).elim
  exact (never_frozen src lock s a).elim

theorem extend_bank (ok : banking src) : banking A := by
  have absent (s : OpenFile P r) (n) (e : s.val.difference = some n) : False :=
    Option.noConfusion (s.property.2.2.2.symm.trans e)
  rintro (i|s) (j|t) n m e a b
  · exact ok i j n m e a b
  · exact (absent t m b).elim
  · exact (absent s n a).elim
  exact (absent s n a).elim

theorem extension (data : ready src lock) :
    uniform A L ↔ uniform src lock := by
  rw [Catalog.exact _ _ (extended_ready src lock data),Catalog.exact _ _ data]
  constructor
  · rintro ⟨court,bank⟩
    exact ⟨fun i j => court (.inl i) (.inl j),fun i j => bank (.inl i) (.inl j)⟩
  rintro ⟨court,bank⟩
  exact ⟨extend_court src lock court,extend_bank src bank⟩

end Catalog

end Obligations.Audit.BookFill.Versions
