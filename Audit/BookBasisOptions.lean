import Audit.BookBasisSearch
namespace Obligations.Audit.BookBasis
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

def issued (q : Paragraph) (f : Report K V) :=
  ∃ x, Witness (localAt refs F (index refs (q,()))).model
    (inputs refs F S (index refs (q,()))) x ∧ (F).write (q,()) x = f

def lists (rows : Paragraph → List (Report K V)) :=
  ∀ q f, f ∈ rows q ↔ issued refs t u r q f

theorem finiteRow (ok : validAt refs T u r) (q : Paragraph)
    (active : t.active (q,()) u = true) :
    ∃ ys : List (Report K V), ∀ f, f ∈ ys ↔ issued refs t u r q f := by
  let i := (q,())
  have v := ok i active
  obtain ⟨xs,good,all⟩ := LocalVariants.finite_witnesses (number refs (index refs i))
    ((F).args (index refs i)) (inputs refs F S (index refs i)) v.1
  refine ⟨xs.map ((F).write i),fun f => ?_⟩
  constructor
  · intro m
    obtain ⟨x,b,rfl⟩ := List.mem_map.mp m
    exact ⟨x,good x b,rfl⟩
  rintro ⟨x,w,rfl⟩
  obtain ⟨y,b,same⟩ := all x w
  exact List.mem_map.mpr ⟨y,b,(v.2 x y w (good y b) same).symm⟩

theorem finiteLists (ok : validAt refs T u r) (active : ∀ q, t.active (q,()) u = true) :
    ∃ rows, lists refs t u r rows := by
  have choices := fun q => finiteRow refs t u r ok q (active q)
  exact ⟨fun q => (choices q).choose,fun q => (choices q).choose_spec⟩

def table (rows : Paragraph → List (Report K V)) := ParagraphReview.paragraphs.map rows

theorem table_exact (active : ∀ q, t.active (q,()) u = true) (rows : Paragraph → List (Report K V))
    (exactRows : lists refs t u r rows) (o : Outcome K V) :
    common refs F S o ↔ ∀ row ∈ table rows, ∃ f ∈ row, extendsReport o f := by
  rw [BookColumns.joint]
  constructor
  · intro yes row m
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp m
    obtain ⟨x,h,e⟩ := yes (q,()) (active q)
    exact ⟨_,(exactRows q _).mpr ⟨x,h,rfl⟩,e⟩
  rintro h ⟨q,_⟩ _
  obtain ⟨f,b,e⟩ := h (rows q) (List.mem_map.mpr ⟨q,ParagraphReview.covers _,rfl⟩)
  obtain ⟨x,w,rfl⟩ := (exactRows q f).mp b
  exact ⟨x,w,e⟩

end Obligations.Audit.BookBasis
