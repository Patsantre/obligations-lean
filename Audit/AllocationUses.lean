import Audit.AllocationConflict
import Audit.LocalVariants

/- Реконструкция. Полный локальный исход может ограничивать несколько
денежных полей. Для конкретного дела связь задаётся отдельно. -/
namespace Obligations.Audit.AllocationUses
open Consistency Composition Paragraphs LocalVariants AllocationSearch
open ReturnCapacity (sum distinct)
variable {I J H R : Type}

structure Use (I H R : Type) where
  number : Paragraph
  args : (entry number).schema.Parameters
  inputs : Projection H R (instanceAt number args).History (instanceAt number args).Reading
  active : Assessment H R → Prop
  link : (instanceAt number args).Outcome → Bounds I

variable (ids : List I) (total : Nat) (base : Bounds I) (u : Use I H R) (a : Assessment H R)

def Valid := u.active a →
  let m := (instanceAt u.number u.args).model
  m.admissible (u.inputs a) ∧
  ∀ x y, Witness m (u.inputs a) x → Witness m (u.inputs a) y →
    same u.number m (u.inputs a) x y → u.link x = u.link y

def Allows (plan : I → Nat) := u.active a →
  ∃ x, Witness (instanceAt u.number u.args).model (u.inputs a) x ∧ Fits ids (u.link x) plan

def Represents (rs : List (Bounds I)) :=
  ∀ plan, Fits ids base plan → sum plan ids = total →
    (Allows ids u a plan ↔ ∃ r ∈ rs, Fits ids r plan)

theorem finite (ok : Valid u a) : ∃ rs, Represents ids total base u a rs := by
  by_cases on : u.active a
  · obtain ⟨xs,sound,all⟩ := finite_witnesses u.number u.args (u.inputs a) (ok on).1
    refine ⟨xs.map u.link,?_⟩
    intro plan _ _
    constructor
    · intro h
      obtain ⟨x,w,fit⟩ := h on
      obtain ⟨y,mem,eq⟩ := all x w
      rw [(ok on).2 x y w (sound y mem) eq] at fit
      exact ⟨_,List.mem_map.mpr ⟨y,mem,rfl⟩,fit⟩
    · rintro ⟨r,m,fit⟩ _
      obtain ⟨x,mx,rfl⟩ := List.mem_map.mp m
      exact ⟨x,sound x mx,fit⟩
  · refine ⟨[base],?_⟩
    intro plan fit _
    exact ⟨fun _ => ⟨base,.head _,fit⟩,fun _ h => False.elim (on h)⟩

theorem single (ok : Valid u a) (rigid : u.active a → fixed u.number = true) :
    ∃ r, Represents ids total base u a [r] := by
  by_cases on : u.active a
  · obtain ⟨x,w⟩ := (instanceAt u.number u.args).registered.realizable (entry u.number).proved
      (u.inputs a) (ok on).1
    refine ⟨u.link x,?_⟩
    intro plan _ _
    constructor
    · intro h
      obtain ⟨y,v,fit⟩ := h on
      have eq := fixed_same _ (rigid on) _ _ _ _ (ok on).1 v w
      rw [(ok on).2 _ _ v w eq] at fit
      exact ⟨_,.head _,fit⟩
    · rintro ⟨r,m,fit⟩ _
      simp at m
      subst r
      exact ⟨x,w,fit⟩
  · refine ⟨base,?_⟩
    intro plan fit _
    exact ⟨fun _ => ⟨base,.head _,fit⟩,fun _ h => False.elim (on h)⟩

variable (uses : J → Use I H R)

def Joint (x : I → Nat) := Fits ids base x ∧ sum x ids = total ∧ ∀ j, Allows ids (uses j) a x

theorem search_exact [DecidableEq I] (d : distinct ids) (js : List J)
    (all : ∀ j, (uses j).active a → j ∈ js) (rows : J → List (Bounds I))
    (ok : ∀ j ∈ js, Represents ids total base (uses j) a (rows j)) :
    (∀ x ∈ search ids total rows js base, Joint ids total base a uses x) ∧
    ((∃ x, x ∈ search ids total rows js base) ↔ ∃ x, Joint ids total base a uses x) := by
  have good (x) (mem : x ∈ search ids total rows js base) : Joint ids total base a uses x := by
    obtain ⟨fit,eq,each⟩ := sound ids total rows d js base x mem
    refine ⟨fit,eq,?_⟩
    intro j h
    exact (ok j (all j h) x fit eq).mpr (each j (all j h)) h
  refine ⟨good,⟨fun ⟨x,m⟩ => ⟨x,good x m⟩,?_⟩⟩
  rintro ⟨x,fit,eq,each⟩
  exact complete ids total rows js base x fit eq (fun j m => (ok j m x fit eq).mp (each j))

theorem small_groups [DecidableEq I] (d : distinct ids)
    (one : ∀ j, ∃ r, Represents ids total base (uses j) a [r]) :
    (∃ x, Joint ids total base a uses x) ↔
      ∀ js : List J, js.length ≤ ids.length →
        ∃ x, Fits ids base x ∧ sum x ids = total ∧ ∀ j ∈ js, Allows ids (uses j) a x := by
  constructor
  · rintro ⟨x,fit,eq,each⟩ js _
    exact ⟨x,fit,eq,fun j _ => each j⟩
  intro small
  let row := fun j => (one j).choose
  have conv (j x) (fit : Fits ids base x) (eq : sum x ids = total) :
      Allows ids (uses j) a x ↔ Fits ids (row j) x := by
    simpa [row] using (one j).choose_spec x fit eq
  have tests (js : List J) (len : js.length ≤ ids.length) :
      AllocationConflict.Compatible ids total base row js := by
    obtain ⟨x,b,t,all⟩ := small js len
    exact ⟨x,b,t,fun j m => (conv j x b t).mp (all j m)⟩
  obtain ⟨x,b,t,all⟩ := (AllocationConflict.sharp_test ids total base row d).mpr tests
  exact ⟨x,b,t,fun j => (conv j x b t).mpr (all j)⟩

open ParagraphSources
abbrev Active := {j // (uses j).active a}
abbrev Outcome := (I → Nat) × ((j : Active a uses) →
  (instanceAt (uses j.val).number (uses j.val).args).Outcome)

def apps : Applications (Active a uses) H R (Outcome a uses) where
  number j := (uses j.val).number
  part j := bookPart (uses j.val).number (uses j.val).args (uses j.val).inputs
    (fun o => o.2 j) (uses j.val).active
  registered j := (instanceAt (uses j.val).number (uses j.val).args).registered

def linked (_ : Assessment H R) (o : Outcome a uses) :=
  Fits ids base o.1 ∧ sum o.1 ids = total ∧
  ∀ j : Active a uses, Fits ids ((uses j.val).link (o.2 j)) o.1

def model := Family.model (apps a uses).atParagraph (fun b => b = a)
  (linked ids total base a uses)

theorem lift (x : I → Nat) : Joint ids total base a uses x ↔
    ∃ o : Outcome a uses, o.1 = x ∧ Witness (model ids total base a uses) a o := by
  constructor
  · rintro ⟨b,t,all⟩
    let take := fun j : Active a uses => all j.val j.property
    refine ⟨⟨x,fun j => (take j).choose⟩,rfl,?_⟩
    apply (Applications.witness_iff ..).mpr
    exact (Family.witness_iff ..).mpr
      ⟨⟨b,t,fun j => (take j).choose_spec.2⟩,fun j _ => (take j).choose_spec.1⟩
  · rintro ⟨o,rfl,w⟩
    obtain ⟨⟨b,t,fit⟩,all⟩ := (Family.witness_iff ..).mp ((Applications.witness_iff ..).mp w)
    exact ⟨b,t,fun j h => ⟨o.2 ⟨j,h⟩,all ⟨j,h⟩ h,fit ⟨j,h⟩⟩⟩

end Obligations.Audit.AllocationUses
