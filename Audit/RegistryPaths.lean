import Audit.BinaryReports
import Audit.GuaranteeVariants

namespace Obligations.Audit.RegistryPaths
open Consistency ParagraphFields Paragraphs LocalVariants BinaryReports

variable {H R K I : Type} {V : K → Type}

/-- Оставшиеся три номера проверяются с перебором вариантов. -/
def narrow : Paragraph → Bool
  | ⟨.security,⟨21,_⟩⟩ => true
  | p => fixed p

theorem exceptions : ParagraphReview.paragraphs.filter (fun p => !narrow p) =
    [⟨.security,4⟩,⟨.security,11⟩,⟨.security,19⟩] := rfl
example : (ParagraphReview.paragraphs.filter narrow).length = 102 := rfl

variable (u : Use H R K V) (a : Assessment H R)
abbrev Pair (K : Type) (V : K → Type) := Bool → Report K V

def Represents (pair : Pair K V) :=
  ∀ o, accepts u a o ↔ ∃ b, extendsReport o (pair b)

private theorem two (p : Paragraph) (yes : narrow p = true)
    (args : (entry p).schema.Parameters) (input)
    (ok : (instanceAt p args).model.admissible input) :
    let m := (instanceAt p args).model
    ∃ x y, Composition.Witness m input x ∧ Composition.Witness m input y ∧
      ∀ z, Composition.Witness m input z → same p m input z x ∨ same p m input z y := by
  intro m
  obtain ⟨x,w⟩ := (instanceAt p args).registered.realizable (entry p).proved input ok
  by_cases f : fixed p = true
  · exact ⟨x,x,w,w,fun z h => .inl (fixed_same p f args input z x ok h w)⟩
  have eq : p = ⟨.security,21⟩ := by
    unfold narrow at yes
    split at yes
    · rfl
    · contradiction
  subst p
  let choices := candidates ⟨.security,21⟩ args input
  have cover (z) (v : Composition.Witness m input z) : z ∈ choices :=
    variable_cases _ f args input z v
  by_cases extra : ∃ y, Composition.Witness m input y ∧ y ≠ x
  · obtain ⟨y,h,diff⟩ := extra
    refine ⟨x,y,w,h,?_⟩
    intro z v
    have one := cover x w
    have other := cover y h
    have last := cover z v
    simp only [choices,candidates,List.mem_cons,List.not_mem_nil,or_false] at one other last
    change z = x ∨ z = y
    rcases one with e|e <;> rcases other with g|g <;> rcases last with l|l <;>
      first | exact .inl (l.trans e.symm) | exact .inr (l.trans g.symm) | exact False.elim (diff (g.trans e.symm))
  · exact ⟨x,x,w,w,fun z v => .inl (show z = x from Classical.byContradiction fun ne => extra ⟨z,v,ne⟩)⟩

theorem pair_exists (ok : validUse u a) (yes : u.applies a → narrow u.number = true) :
    ∃ pair, Represents u a pair := by
  by_cases active : u.applies a
  · obtain ⟨adm,encode⟩ := ok active
    obtain ⟨x,y,w,h,all⟩ := two _ (yes active) _ _ adm
    refine ⟨fun b => if b then u.encode y else u.encode x,?_⟩
    intro o
    constructor
    · intro acc
      obtain ⟨z,v,ext⟩ := acc active
      rcases all z v with l|r
      · rw [encode z x v w l] at ext; exact ⟨false,ext⟩
      · rw [encode z y v h r] at ext; exact ⟨true,ext⟩
    · rintro ⟨b,ext⟩ _
      cases b
      · exact ⟨x,w,ext⟩
      · exact ⟨y,h,ext⟩
  · exact ⟨fun _ _ => none,fun o => ⟨fun _ => ⟨false,by simp [extendsReport]⟩,
      fun _ h => False.elim (active h)⟩⟩

def Menu (options : List (Pair K V)) :=
  (∀ o, accepts u a o ↔ ∃ pair ∈ options, ∃ b, extendsReport o (pair b)) ∧
  ((u.applies a → narrow u.number = true) → options.length = 1)

theorem menu_exists (ok : validUse u a) : ∃ options, Menu u a options := by
  by_cases small : u.applies a → narrow u.number = true
  · obtain ⟨pair,rep⟩ := pair_exists u a ok small
    exact ⟨[pair],fun o => by simpa using rep o,fun _ => rfl⟩
  · have active : u.applies a := Classical.byContradiction fun no =>
      small (fun h => False.elim (no h))
    obtain ⟨valid,eq⟩ := ok active
    obtain ⟨xs,sound,all⟩ := finite_witnesses _ _ _ valid
    refine ⟨xs.map (fun x _ => u.encode x),?_,fun h => False.elim (small h)⟩
    intro o
    constructor
    · intro acc
      obtain ⟨x,w,ext⟩ := acc active
      obtain ⟨y,mem,s⟩ := all x w
      rw [eq x y w (sound y mem) s] at ext
      exact ⟨_,List.mem_map.mpr ⟨y,mem,rfl⟩,false,ext⟩
    · rintro ⟨pair,m,_,ext⟩ _
      obtain ⟨y,mem,rfl⟩ := List.mem_map.mp m
      exact ⟨y,sound y mem,ext⟩

variable (uses : I → Use H R K V) (fallback : Outcome K V)
  (pairs : I → Pair K V)

def graph (p : Node I) := pairs p.1 p.2

theorem narrow_iff (rep : ∀ i, Represents (uses i) a (pairs i)) :
    (∃ o, ∀ i, accepts (uses i) a o) ↔ ¬ Cycle (graph pairs) := by
  rw [← exact_criterion (graph pairs) fallback]
  exact ⟨fun ⟨o,w⟩ => ⟨o,fun i => (rep i o).mp (w i)⟩,
    fun ⟨o,w⟩ => ⟨o,fun i => (rep i o).mpr (w i)⟩⟩

variable (options : I → List (Pair K V))

theorem registry_iff (menus : ∀ i, Menu (uses i) a (options i)) :
    (∃ o, ∀ i, accepts (uses i) a o) ↔
      ∃ selected : I → Pair K V, (∀ i, selected i ∈ options i) ∧ ¬ Cycle (graph selected) := by
  constructor
  · rintro ⟨o,w⟩
    obtain ⟨selected,ok⟩ := Classical.axiomOfChoice fun i => ((menus i).1 o).mp (w i)
    exact ⟨selected,fun i => (ok i).1,sound _ o (fun i => (ok i).2)⟩
  · rintro ⟨selected,ok,no⟩
    obtain ⟨o,all⟩ := (exact_criterion _ fallback).mpr no
    exact ⟨o,fun i => ((menus i).1 o).mpr ⟨_,ok i,all i⟩⟩

/-- На каждом конечном поднаборе требуется перебрать только варианты
для гл. 3 §§ 5, 12, 20. Несовместимость обнаруживает конечная цепочка
в каждой ветви одного конечного поднабора. -/
def Refuted (ids : List I) :=
  ∀ selected : {i // i ∈ ids} → Pair K V,
    (∀ i, selected i ∈ options i.val) → Cycle (graph selected)

theorem finite_refutation (ok : ∀ i, validUse (uses i) a)
    (menus : ∀ i, Menu (uses i) a (options i)) :
    (¬ ∃ o, ∀ i, accepts (uses i) a o) ↔ ∃ ids, Refuted options ids := by
  have each (ids : List I) :
      (∃ o, ∀ i ∈ ids, accepts (uses i) a o) ↔ ¬ Refuted options ids := by
    let sub := fun i : {i // i ∈ ids} => uses i.val
    have eq := registry_iff a sub fallback (fun i => options i.val) (fun i => menus i.val)
    constructor
    · rintro ⟨o,w⟩ bad
      obtain ⟨selected,mem,no⟩ := eq.mp ⟨o,fun i => w _ i.property⟩
      exact no (bad selected mem)
    · intro h
      have possible : ∃ o, ∀ i, accepts (sub i) a o := by
        apply Classical.byContradiction
        exact fun no => h fun sel mem => Classical.byContradiction fun good =>
          no (eq.mpr ⟨sel,mem,good⟩)
      obtain ⟨o,w⟩ := possible
      exact ⟨o,fun i m => w ⟨i,m⟩⟩
  rw [archive_iff a uses ok]
  exact ⟨fun no => Classical.byContradiction fun h => no fun ids =>
    (each ids).mpr (fun bad => h ⟨ids,bad⟩),
    fun ⟨ids,bad⟩ all => (each ids).mp (all ids) bad⟩

end Obligations.Audit.RegistryPaths
