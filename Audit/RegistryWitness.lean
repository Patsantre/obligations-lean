import Audit.PathWitness

namespace Obligations.Audit.RegistryWitness
open Consistency Composition Paragraphs ParagraphFields LocalVariants RegistryPaths
open RegistrySearch PathWitness VariantEnumeration

variable {H R K I : Type} {V : K → Type}

theorem packed (xs : List (Report K V)) (pair : Pair K V) (m : pair ∈ pack xs) (b : Bool) :
    pair b ∈ xs := by
  match xs with
  | [] => contradiction
  | [x] =>
    simp [pack] at m
    subst pair
    exact List.Mem.head _
  | x :: y :: xs =>
    rw [pack] at m
    rcases List.mem_cons.mp m with rfl | m
    · cases b; exact List.Mem.head _; exact List.Mem.tail _ (List.Mem.head _)
    · exact List.Mem.tail _ (List.Mem.tail _ (packed xs pair m b))

variable [∀ k, DecidableEq (V k)] (keys : List K)

def matchLine (encode : α → Report K V) (target : Report K V) (x : α) : Option α :=
  if keys.all (fun k => decide (encode x k = target k)) then some x else none

theorem recover_exact (fields : ∀ k, k ∈ keys) (encode : α → Report K V)
    (xs : List α) (target : Report K V) (hit : target ∈ xs.map encode) :
    ∃ x ∈ xs, first (matchLine keys encode target) xs = some x ∧ encode x = target := by
  obtain ⟨x,m,rfl⟩ := List.mem_map.mp hit
  have found : (first (matchLine keys encode (encode x)) xs).isSome = true := by
    rw [first_some]
    exact List.any_eq_true.mpr ⟨x,m,by simp [matchLine,List.all_eq_true]⟩
  cases run : first (matchLine keys encode (encode x)) xs with
  | none => rw [run] at found; contradiction
  | some y =>
    obtain ⟨z,mem,matchOk⟩ := first_ok _ _ _ run
    unfold matchLine at matchOk
    split at matchOk
    · rename_i all
      cases matchOk
      exact ⟨y,mem,rfl,funext fun k => of_decide_eq_true (List.all_eq_true.mp all k (fields k))⟩
    · contradiction

variable (u : Use H R K V) (a : Assessment H R) [Decidable (u.applies a)] (seed : Evidence u a)

def recover (target : Report K V) : Option (Input u) :=
  if active : u.applies a then
    match h : solver u.number with
    | some s => first (matchLine keys u.encode target) (s.run u.args (u.inputs a))
    | none => some (seed active ((fixed_iff _).mp h)).val
  else none

def Local (target : Report K V) (answer : Option (Input u)) :=
  ((u.applies a) → ∃ x, answer = some x ∧
    Witness (instanceAt u.number u.args).model (u.inputs a) x ∧ u.encode x = target) ∧
  (¬ u.applies a → answer = none ∧ target = fun _ => none)

theorem local_ok (fields : ∀ k, k ∈ keys) (ok : validUse u a)
    (pair : Pair K V) (member : pair ∈ menu u a seed) (b : Bool) :
    Local u a (pair b) (recover keys u a seed (pair b)) := by
  unfold menu at member
  unfold recover
  split
  · rename_i active
    rw [dif_pos active] at member
    refine ⟨fun _ => ?_,fun h => False.elim (h active)⟩
    split
    · rename_i s h
      split at member
      · rename_i v eq
        cases Option.some.inj (eq.symm.trans h)
        obtain ⟨x,m,run,eq⟩ := recover_exact keys fields u.encode _ _ (packed _ _ member b)
        exact ⟨x,run,(s.exact _ _ (ok active).1 _).mp m,eq⟩
      · rename_i eq; rw [h] at eq; contradiction
    · rename_i h
      split at member
      · rename_i v eq; rw [h] at eq; contradiction
      · simp at member
        subst pair
        exact ⟨_,rfl,(seed active ((fixed_iff _).mp h)).property,rfl⟩
  · rename_i inactive
    simp [inactive] at member
    subst pair
    exact ⟨fun h => False.elim (inactive h),fun _ => ⟨rfl,rfl⟩⟩

variable (uses : I → Use H R K V)

/-- Незаданные поля не заполняются при поиске. Полный исход можно
получить с любой подстановкой для оставшихся полей. -/
structure Record where
  report : Report K V
  answers : (i : I) → Option (Input (uses i))

def output (data : Record uses) (fallback : Outcome K V) : RegistryModel.Result uses :=
  (complete fallback data.report,data.answers)

def Source (data : Record uses) (k : K) (v : V k) :=
  ∃ i x, (uses i).applies a ∧ data.answers i = some x ∧ (uses i).encode x k = some v

def Verified (data : Record uses) :=
  (∀ fallback domain, Witness (RegistryModel.model uses domain) a (output uses data fallback)) ∧
  ∀ k v, data.report k = some v ↔ Source a uses data k v

variable (ids : List I) (lines : I → Report K V)
def merge : Report K V := fun k => first (fun i => lines i k) ids

theorem merge_exact (cover : ∀ i, i ∈ ids) (o : Outcome K V)
    (all : ∀ i, extendsReport o (lines i)) (k : K) (v : V k) :
    merge ids lines k = some v ↔ ∃ i, lines i k = some v := by
  constructor
  · intro h
    obtain ⟨i,_,set⟩ := first_ok (fun i => lines i k) ids v h
    exact ⟨i,set⟩
  · rintro ⟨i,hi⟩
    have read : (merge ids lines k).isSome = true := by
      rw [merge,first_some]
      exact List.any_eq_true.mpr ⟨i,cover i,by simp [hi]⟩
    cases h : merge ids lines k with
    | none => rw [h] at read; contradiction
    | some w =>
      obtain ⟨j,_,hj⟩ := first_ok (fun j => lines j k) ids w h
      exact congrArg some ((all j k w hj).symm.trans (all i k v hi))

theorem assemble (cover : ∀ i, i ∈ ids) (o : Outcome K V)
    (all : ∀ i, extendsReport o (lines i)) (data : Record uses)
    (eq : data.report = merge ids lines)
    (localOk : ∀ i, Local (uses i) a (lines i) (data.answers i)) :
    Verified a uses data := by
  have preserve (fallback) (i) :
      extendsReport (complete fallback data.report) (lines i) := by
    intro k v h
    have set := (merge_exact ids lines cover o all k v).mpr ⟨i,h⟩
    simp [PathWitness.complete,eq,set]
  constructor
  · intro fallback domain
    constructor
    · intro i
      refine ⟨?_,fun off => ((localOk i).2 off).1⟩
      intro active
      obtain ⟨x,hit,w,line⟩ := (localOk i).1 active
      exact ⟨x,hit,w.1,line.symm ▸ preserve fallback i⟩
    · rintro _ _ _ ⟨i,n,c,f,rfl,rfl,active,rule,rfl⟩
      obtain ⟨x,hit,w,_⟩ := (localOk i).1 active
      exact ⟨x,hit,w.2 n c f rule⟩
  · intro k v
    rw [eq,merge_exact ids lines cover o all]
    constructor
    · rintro ⟨i,h⟩
      by_cases active : (uses i).applies a
      · obtain ⟨x,hit,_,line⟩ := (localOk i).1 active
        exact ⟨i,x,active,hit,by rw [line,h]⟩
      · rw [((localOk i).2 active).2] at h; contradiction
    · rintro ⟨i,x,active,hit,h⟩
      obtain ⟨y,mem,_,line⟩ := (localOk i).1 active
      cases Option.some.inj (hit.symm.trans mem)
      exact ⟨i,by rw [← line,h]⟩

variable [DecidableEq I] [∀ i, Decidable ((uses i).applies a)]
  (input : ∀ i, Evidence (uses i) a)

def build (choice : I → Pair K V) : Record uses :=
  let chosen := select (PathSearch.reach (vertices ids) keys (graph choice)) ids
  let line := fun i => choice i (locate chosen i)
  ⟨merge ids line,fun i => recover keys (uses i) a (input i) (line i)⟩

def solve : Option (Record uses) :=
  (branch (vertices ids) keys (fun i => menu (uses i) a (input i)) ids
    (fun _ _ _ => none)).map (build keys a uses ids input)

theorem agrees :
    (solve keys a uses ids input).isSome = check a uses ids keys input := by
  unfold solve check PathSearch.search
  rw [← found]
  cases branch (vertices ids) keys (fun i => menu (uses i) a (input i)) ids
      (fun _ _ _ => none) <;> rfl

variable (fallback : Outcome K V)
  (cover : ∀ i, i ∈ ids) (fields : ∀ k, k ∈ keys) (valid : ∀ i, validUse (uses i) a)

theorem verified (data : Record uses)
    (ok : solve keys a uses ids input = some data) : Verified a uses data := by
  unfold solve at ok
  cases run : branch (vertices ids) keys (fun i => menu (uses i) a (input i)) ids
      (fun _ _ _ => none) with
  | none => rw [run] at ok; contradiction
  | some choice =>
    rw [run] at ok
    cases ok
    let chosen := select (PathSearch.reach (vertices ids) keys (graph choice)) ids
    have result := PathWitness.realize _ _ _ ids cover fields (vertices_all ids cover) fallback choice run
    exact assemble a uses ids (fun i => choice i (locate chosen i)) cover _
      (fun i => (result i).2) _ rfl (fun i =>
        local_ok keys (uses i) a (input i) fields (valid i) (choice i) (result i).1 _)

theorem failure (domain : Assessment H R → Prop) :
    solve keys a uses ids input = none ↔
      ¬ ∃ out, Witness (RegistryModel.model uses domain) a out := by
  rw [← check_iff a uses ids keys fallback cover fields valid input domain,← agrees]
  cases solve keys a uses ids input <;> simp

end Obligations.Audit.RegistryWitness
