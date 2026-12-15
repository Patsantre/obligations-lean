import Audit.BookProjectionUnion
namespace Obligations.Audit.BookProjection
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity BookReadings BookBasis
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
variable {K : Type} {V : K → Type}

variable {C E H : Type}
  (refs : Paragraph × Unit → Reference C E)
  (t : BookColumns.Table refs H K V)
  (u : Assessment H Unit) (r : Profile)
local notation "T" => BookColumns.plan refs t
local notation "F" => BookColumns.book refs t
local notation "S" => assess u r
variable (rows : Paragraph → List (Report K V))

def selected := ∀ q, t.active (q,()) u = true →
  ∀ f, f ∈ rows q ↔ issued refs t u r q f

def live := ParagraphReview.paragraphs.filter fun q => t.active (q,()) u

theorem live_iff (q : Paragraph) : q ∈ live refs t u ↔ t.active (q,()) u = true := by
  rw [live,List.mem_filter,and_iff_right (ParagraphReview.covers q)]

def matrix := (live refs t u).map rows

theorem finite (ok : validAt refs T u r) : ∃ data, selected refs t u r data := by
  have one (q : Paragraph) : ∃ xs : List (Report K V), t.active (q,()) u = true →
      ∀ f, f ∈ xs ↔ issued refs t u r q f := by
    by_cases e : t.active (q,()) u = true
    · obtain ⟨xs,h⟩ := finiteRow refs t u r ok q e
      exact ⟨xs,fun _ => h⟩
    exact ⟨[],fun h => (e h).elim⟩
  exact ⟨fun q => (one q).choose,fun q => (one q).choose_spec⟩

theorem active_exact (ok : selected refs t u r rows) (o : Outcome K V) :
    common refs F S o ↔ ∀ row ∈ matrix refs t u rows, ∃ f ∈ row, extendsReport o f := by
  rw [BookColumns.joint]
  constructor
  · intro h row m
    obtain ⟨q,l,rfl⟩ := List.mem_map.mp m
    have on := (live_iff refs t u q).mp l
    obtain ⟨x,w,e⟩ := h (q,()) on
    exact ⟨_,(ok q on _).mpr ⟨x,w,rfl⟩,e⟩
  rintro h ⟨q,_⟩ on
  obtain ⟨f,m,e⟩ := h _ (List.mem_map.mpr ⟨q,(live_iff refs t u q).mpr on,rfl⟩)
  obtain ⟨x,w,rfl⟩ := (ok q on f).mp m
  exact ⟨x,w,e⟩

end Obligations.Audit.BookProjection
