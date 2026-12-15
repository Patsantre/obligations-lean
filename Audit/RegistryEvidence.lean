import Audit.RegistryIdentityReduction
import Audit.DatedObservations

namespace Obligations.Audit.RegistryEvidence
open Consistency Composition RegistryIdentity LocalVariants
open Surety (Moment)
open DatedObservations (le_trans)
variable {I C E A R K : Type} {V : K → Type}

structure Notice (A : Type) where
  received : Moment
  body : A
  deriving DecidableEq

abbrev File (A : Type) := List (Notice A)

variable (event : A → Moment) (xs : File A) (cut known : Moment)

def visible (doc : Notice A) :=
  !cut.before (event doc.body) && !known.before doc.received

def slice := xs.filter (visible event cut known)

theorem member (doc : Notice A) :
    doc ∈ slice event xs cut known ↔
      doc ∈ xs ∧ cut.before (event doc.body) = false ∧ known.before doc.received = false := by
  simp [slice,visible,List.mem_filter]

theorem hidden (doc : Notice A)
    (late : cut.before (event doc.body) = true ∨ known.before doc.received = true) :
    slice event (doc :: xs) cut known = slice event xs cut known := by
  rcases late with h|h <;> simp [slice,List.filter,visible,h]

theorem restrict (t u : Moment) (past : cut.before t = false) (seen : known.before u = false) :
    slice event (slice event xs cut known) t u = slice event xs t u := by
  induction xs with
  | nil => rfl
  | cons doc xs ih =>
    have sub : visible event t u doc = true → visible event cut known doc = true := by
      simp only [visible,Bool.and_eq_true,Bool.not_eq_true']
      exact fun h => ⟨le_trans h.1 past,le_trans h.2 seen⟩
    unfold slice at *
    cases h : visible event t u doc with
    | true => simp [List.filter,h,sub h,ih]
    | false => cases b : visible event cut known doc <;> simp [List.filter,b,h,ih]

variable (refs : I → Reference C E) (d : Data refs (File A) R K V)
  (a : Assessment (File A) R)

def window (s : Slot refs) :=
  slice event xs s.val.2.2.2.1 s.val.2.2.2.2

def localDate (i : I) : Assessment (File A) R :=
  ⟨window event a.history refs (index refs i),(refs i).cut,(refs i).known,a.reading⟩

/-- Отбор предшествует как определению применимости, так и извлечению фактов. -/
def bounded : Data refs (File A) R K V :=
  {d with facts := fun s ys => d.facts s (window event ys refs s)
          active := fun i t => d.active i (localDate event refs t i)}

def within := ∀ i, a.cut.before (refs i).cut = false ∧
  a.knownThrough.before (refs i).known = false

def agrees (b : Assessment (File A) R) :=
  a.reading = b.reading ∧ ∀ s, window event a.history refs s = window event b.history refs s

def truncate : Assessment (File A) R :=
  {a with history := slice event a.history a.cut a.knownThrough}

theorem truncated (ok : within refs a) :
    agrees event refs a (truncate event a) := by
  refine ⟨rfl,?_⟩
  rintro ⟨k,i,h⟩
  subst k
  exact (restrict event a.history a.cut a.knownThrough _ _ (ok i).1 (ok i).2).symm

theorem unchanged (doc : Notice A) (ok : within refs a)
    (late : a.cut.before (event doc.body) = true ∨ a.knownThrough.before doc.received = true) :
    agrees event refs a {a with history := doc :: a.history} := by
  refine ⟨rfl,?_⟩
  rintro ⟨k,i,h⟩
  subst k
  have eq := congrArg (fun ys => slice event ys (refs i).cut (refs i).known)
    (hidden event a.history a.cut a.knownThrough doc late)
  simp only [restrict _ _ _ _ _ _ (ok i).1 (ok i).2] at eq
  exact eq.symm

end Obligations.Audit.RegistryEvidence
