import Audit.VariantEnumeration

namespace Obligations.Audit.RegistrySearch
open Consistency Composition Paragraphs ParagraphFields LocalVariants RegistryPaths
open VariantEnumeration BinaryReports

variable {K : Type} {V : K → Type}

/-- Два соседних варианта занимают одну ветвь. -/
def pack : List (Report K V) → List (Pair K V)
  | [] => []
  | [x] => [fun _ => x]
  | x :: y :: xs => (fun b => if b then y else x) :: pack xs

theorem pack_iff (xs : List (Report K V)) (o : Outcome K V) :
    (∃ pair ∈ pack xs, ∃ b, extendsReport o (pair b)) ↔ ∃ x ∈ xs, extendsReport o x := by
  match xs with
  | [] => simp [pack]
  | [x] => simp [pack]
  | x :: y :: xs =>
    rw [pack]
    constructor
    · rintro ⟨pair,m,b,ext⟩
      rcases List.mem_cons.mp m with rfl | m
      · cases b
        · exact ⟨x,.head _,ext⟩
        · exact ⟨y,.tail _ (.head _),ext⟩
      · obtain ⟨z,h,w⟩ := (pack_iff xs o).mp ⟨_,m,b,ext⟩
        exact ⟨z,.tail _ (.tail _ h),w⟩
    · rintro ⟨z,h,w⟩
      rcases List.mem_cons.mp h with rfl | m
      · exact ⟨_,.head _,false,w⟩
      rcases List.mem_cons.mp m with rfl | m
      · exact ⟨_,.head _,true,w⟩
      obtain ⟨p,h,v⟩ := (pack_iff xs o).mpr ⟨z,m,w⟩
      exact ⟨_,.tail _ h,v⟩

theorem pack_size (xs : List (Report K V)) :
    2 * (pack xs).length = xs.length ∨ 2 * (pack xs).length = xs.length + 1 := by
  match xs with
  | [] => exact .inl rfl
  | [_] => exact .inr rfl
  | x :: y :: xs =>
    have step := pack_size xs
    simp only [pack,List.length_cons]
    omega

variable {I H R : Type} (u : Use H R K V) (a : Assessment H R)

abbrev Input := (instanceAt u.number u.args).Outcome
abbrev Evidence := u.applies a → fixed u.number = true →
  {x : Input u // Witness (instanceAt u.number u.args).model (u.inputs a) x}

theorem evidence_exists (ok : validUse u a) : Nonempty (Evidence u a) := by
  have one (h : u.applies a) := (instanceAt u.number u.args).registered.realizable
    (entry u.number).proved (u.inputs a) (ok h).1
  exact ⟨fun h _ => ⟨(one h).choose,(one h).choose_spec⟩⟩

def menu [Decidable (u.applies a)] (seed : Evidence u a) : List (Pair K V) :=
  if active : u.applies a then
    match h : solver u.number with
    | some s => pack ((s.run u.args (u.inputs a)).map u.encode)
    | none => [fun _ => u.encode (seed active ((fixed_iff _).mp h)).val]
  else [fun _ _ => none]

theorem menu_exact [Decidable (u.applies a)] (seed : Evidence u a) (ok : validUse u a) :
    Menu u a (menu u a seed) := by
  unfold menu
  split
  · rename_i active
    obtain ⟨valid,eq⟩ := ok active
    split
    · rename_i s h
      constructor
      · intro o
        rw [pack_iff]
        constructor
        · intro accepted
          obtain ⟨x,w,ext⟩ := accepted active
          exact ⟨_,List.mem_map.mpr ⟨x,(s.exact _ _ valid _).mpr w,rfl⟩,ext⟩
        · rintro ⟨r,m,ext⟩ _
          obtain ⟨x,mem,rfl⟩ := List.mem_map.mp m
          exact ⟨x,(s.exact _ _ valid _).mp mem,ext⟩
      · intro small
        have size := pack_size ((s.run u.args (u.inputs a)).map u.encode)
        rw [List.length_map,s.binary (small active)] at size
        omega
    · rename_i h
      let v := seed active ((fixed_iff _).mp h)
      refine ⟨?_,fun _ => rfl⟩
      intro o
      constructor
      · intro accepted
        obtain ⟨x,w,ext⟩ := accepted active
        have same := fixed_same _ ((fixed_iff _).mp h) _ _ _ _ valid w v.property
        rw [eq _ _ w v.property same] at ext
        exact ⟨_,.head _,false,ext⟩
      · rintro ⟨pair,m,b,ext⟩ _
        simp at m; subst pair
        exact ⟨_,v.property,ext⟩
  · rename_i inactive
    exact ⟨fun o => ⟨fun _ => ⟨_,.head _,false,by simp [extendsReport]⟩,
      fun _ h => False.elim (inactive h)⟩,fun _ => rfl⟩

def vertices (ids : List I) := ids.bind fun i => [(i,false),(i,true)]

theorem vertices_all (ids : List I) (cover : ∀ i, i ∈ ids) (p : Node I) :
    p ∈ vertices ids := by
  obtain ⟨i,b⟩ := p
  exact (member_bind ..).mpr ⟨i,cover i,by cases b <;> simp⟩

variable [DecidableEq I] [∀ k, DecidableEq (V k)]
  (uses : I → Use H R K V) [∀ i, Decidable ((uses i).applies a)]
  (ids : List I) (keys : List K)

def check (input : ∀ i, Evidence (uses i) a) : Bool :=
  PathSearch.search (vertices ids) keys (fun i => menu (uses i) a (input i)) ids

theorem check_iff (fallback : Outcome K V)
    (cover : ∀ i, i ∈ ids) (fields : ∀ k, k ∈ keys)
    (valid : ∀ i, validUse (uses i) a) (input : ∀ i, Evidence (uses i) a)
    (domain : Assessment H R → Prop) :
    check a uses ids keys input = true ↔
      ∃ out, Witness (RegistryModel.model uses domain) a out := by
  have eq := PathSearch.verified (vertices ids) keys (fun i => menu (uses i) a (input i))
    a uses fallback (fun i => menu_exact _ _ _ (valid i)) ids (vertices_all ids cover) fields cover
  unfold check
  rw [eq]
  constructor
  · rintro ⟨o,w⟩
    obtain ⟨locals,h⟩ := (RegistryModel.witness_iff uses domain a o).mpr w
    exact ⟨(o,locals),h⟩
  · rintro ⟨⟨o,locals⟩,h⟩
    exact ⟨o,(RegistryModel.witness_iff ..).mp ⟨locals,h⟩⟩

theorem independent (fallback : Outcome K V) (cover : ∀ i, i ∈ ids)
    (fields : ∀ k, k ∈ keys) (valid : ∀ i, validUse (uses i) a)
    (l r : ∀ i, Evidence (uses i) a) :
    check a uses ids keys l = check a uses ids keys r := by
  have eq := fun input => check_iff a uses ids keys fallback cover fields valid input (fun _ => True)
  have both := (eq l).trans (eq r).symm
  cases h : check a uses ids keys l <;> cases g : check a uses ids keys r <;> simp_all only [Bool.false_eq_true,iff_false,iff_self,not_true_eq_false]

end Obligations.Audit.RegistrySearch
