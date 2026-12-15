import Audit.BookPinsJoint
namespace Obligations.Audit.BookPins
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity LocalVariants IdentityCompact
variable {I C E H R K : Type} {V : K → Type}
variable (refs : I → Reference C E) (d : Data refs H R K V) (a : Assessment H R)
variable (valid : ∀ i, validUse (row refs d i) a)

variable {G : Type} (part : Slot refs → G)

def group (g : G) :=
  ∃ (o : Outcome K V) (xs : ∀ s, Option (Answer refs d s)),
    ∀ i, part (index refs i) = g → variableRow refs i → d.active i a = true →
      ∃ x, xs (index refs i) = some x ∧ localOK refs d a i x ∧
        extendsReport o (d.write i x) ∧ respects refs d a i x

def freeWrite (i : I) (k : K) (v : V k) :=
  variableRow refs i ∧ d.active i a = true ∧
  ∃ x, localOK refs d a i x ∧ respects refs d a i x ∧ d.write i x k = some v

def separates :=
  ∀ i j k v w, freeWrite refs d a i k v → freeWrite refs d a j k w →
    v ≠ w → part (index refs i) = part (index refs j)

def put (xs : ∀ s, Option (Answer refs d s)) (k : K) (v : V k) :=
  ∃ i, variableRow refs i ∧ d.active i a = true ∧
    ∃ x, xs (index refs i) = some x ∧ d.write i x k = some v

theorem independent (fallback : Outcome K V) (apart : separates refs d a part) :
    choices refs d a ↔ ∀ g, group refs d a part g := by
  constructor
  · rintro ⟨o,xs,h⟩ g
    exact ⟨o,xs,fun i _ => h i⟩
  intro groups
  letI := Classical.propDecidable
  let sheets := fun g => (groups g).choose
  let rows := fun g => (groups g).choose_spec.choose
  let xs := fun s => rows (part s) s
  have get (i) (v : variableRow refs i) (on : d.active i a = true) :
      ∃ x, xs (index refs i) = some x ∧ localOK refs d a i x ∧
        extendsReport (sheets (part (index refs i))) (d.write i x) ∧ respects refs d a i x :=
    (groups _).choose_spec.choose_spec i rfl v on
  have read (k) (v : V k) (p : put refs d a xs k v) :
      ∃ i, freeWrite refs d a i k v ∧ sheets (part (index refs i)) k = v := by
    obtain ⟨i,m,on,x,eq,w⟩ := p
    obtain ⟨y,e,ok,fit,r⟩ := get i m on
    cases Option.some.inj (eq.symm.trans e)
    exact ⟨i,⟨m,on,x,ok,r,w⟩,fit k v w⟩
  have unique (k) (v w : V k) (p : put refs d a xs k v) (q : put refs d a xs k w) : v = w := by
    obtain ⟨i,m,e⟩ := read k v p
    obtain ⟨j,n,t⟩ := read k w q
    by_cases same : v = w
    · exact same
    rw [apart i j k v w m n same] at e
    exact e.symm.trans t
  let o : Outcome K V := fun k => if h : ∃ v, put refs d a xs k v then h.choose else fallback k
  refine ⟨o,xs,?_⟩
  intro i m on
  obtain ⟨x,e,w,_,r⟩ := get i m on
  refine ⟨x,e,w,?_,r⟩
  intro k v h
  have p : put refs d a xs k v := ⟨i,m,on,x,e,h⟩
  have ex : ∃ u, put refs d a xs k u := ⟨v,p⟩
  dsimp only [o]
  rw [dif_pos ex]
  exact unique k _ _ ex.choose_spec p

end Obligations.Audit.BookPins
