import Audit.BookProjectionRegistry
namespace Obligations.Audit.BookProjection
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity BookReadings BookBasis
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
variable {K : Type} {V : K → Type}

structure Example where
  first : Nat
  second : Nat
  paid : Nat
  bound : SuretyConsistency.FilingBounds
  payment : Bool
  filing : Bool
  linked : Bool

def payment : Paragraph := ⟨.performance,14⟩
def filing : Paragraph := ⟨.security,11⟩

def code : Paragraph → Nat
  | ⟨.performance,⟨14,_⟩⟩ => 1
  | ⟨.security,⟨11,_⟩⟩ => 2
  | _ => 0

def reference (i : Paragraph × Unit) : Reference Unit Unit :=
  ⟨if code i.1 = 1 then payment else filing,(),(),⟨0,0⟩,⟨0,0⟩⟩

def isPay (s : Slot reference) := match number reference s with
  | ⟨.performance,_⟩ => true
  | _ => false

theorem normalized (s : Slot reference) :
    number reference s = if isPay s then payment else filing := by
  obtain ⟨k,i,h⟩ := s
  subst k
  unfold isPay number
  simp only [key,reference]
  split <;> rfl

abbrev Dim := fun _ : Bool => Nat
def source (e : Example) (s : Slot reference) :
    BookColumns.Source Unit Bool Dim (number reference s) :=
  (normalized s).symm ▸ (show BookColumns.Source Unit Bool Dim
    (if isPay s then payment else filing) from by
      cases isPay s
      · exact ⟨PUnit.unit,fun _ => e.bound,fun n k => if k && e.linked then some n else none⟩
      · exact ⟨PUnit.unit,fun _ => ⟨⟨e.first,e.second⟩,e.paid,.firstThen .first⟩,
          fun x k => some (if k then x.first else x.second)⟩)

def exampleTable (e : Example) : BookColumns.Table reference Unit Bool Dim where
  source := source e
  terms _ _ := ⟨none,.prohibited⟩
  active i _ := match code i.1 with
    | 1 => e.payment
    | 2 => e.filing
    | _ => false

def point : Assessment Unit Unit := ⟨(),⟨0,0⟩,⟨0,0⟩,()⟩

def unitInput (p : Paragraph) (h : p = payment ∨ p = filing) :
    ∀ args a, BookDerive.Needed p args a := by
  have val : p = payment ∨ p = filing := h
  letI := BookCore.paragraphEq
  if t : p = payment then
    subst p
    exact fun _ _ => ()
  else
    have same := val.resolve_left t
    subst p
    exact fun _ _ => ()

def facts (e : Example) (r : Profile) : evidence reference (exampleTable e) point r := by
  intro q _
  apply unitInput
  rw [normalized]
  split <;> simp

def trial (e : Example) := solve reference (exampleTable e) point sarbash (facts e sarbash) [true,false]

end Obligations.Audit.BookProjection
