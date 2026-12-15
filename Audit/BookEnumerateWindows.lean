import Audit.BookEnumerateRoots
namespace Obligations.Audit.BookEnumerate
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity BookReadings
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
variable {K : Type} {V : K → Type}

variable {C E H : Type}
  (refs : Paragraph × Unit → Reference C E)
  (t : BookColumns.Table refs H K V)
  (u : Assessment H Unit) (r : Profile)
local notation "T" => BookColumns.plan refs t
local notation "F" => BookColumns.book refs t
local notation "S" => assess u r

open BookBasis
local notation "Ix" => fun q => index refs (q,())
variable (seed : Paragraph → Report K V)

variable [∀ k, DecidableEq (V k)]

theorem every (active : ∀ q, t.active (q,()) u = true) (rows : Paragraph → List (Report K V))
    (ok : lists refs t u r rows) (o : Outcome K V) (w : common refs F S o) (ks : List K) :
    (!(search (fields ks rows) (table rows)).isEmpty) = true := by
  obtain ⟨xs,m,_⟩ := BookBasis.complete (fields ks rows) (table rows) o
    ((table_exact refs t u r active rows ok o).mp w)
  cases e : search (fields ks rows) (table rows) with
  | nil => rw [e] at m; cases m
  | cons => rfl

end Obligations.Audit.BookEnumerate
