import Audit.RegistrySearch

namespace Obligations.Audit.RegistryQueries
open Consistency Composition LocalVariants ParagraphFields Paragraphs RegistrySearch
open VariantEnumeration BinaryReports RegistryPaths

variable {H R K I : Type} {V : K → Type}
  (u : Use H R K V) (a : Assessment H R)
  (test : Option (Input u) → Bool)

/-- Вопрос о зачёте или новации не различает ответы, совпадающие
в пределах наблюдаемых выводов источника. -/
def Observable := u.applies a → ∀ x y,
  Witness (instanceAt u.number u.args).model (u.inputs a) x →
  Witness (instanceAt u.number u.args).model (u.inputs a) y →
  same u.number (instanceAt u.number u.args).model (u.inputs a) x y →
  test (some x) = test (some y)

def allowed (o : Outcome K V) :=
  (u.applies a → ∃ x, Witness (instanceAt u.number u.args).model (u.inputs a) x ∧
    extendsReport o (u.encode x) ∧ test (some x) = true) ∧
  (¬ u.applies a → test none = true)

variable [Decidable (u.applies a)] (seed : Evidence u a)

def options : List (Pair K V) :=
  if on : u.applies a then
    match h : solver u.number with
    | some s => pack (((s.run u.args (u.inputs a)).filter fun x => test (some x)).map u.encode)
    | none =>
      let x := (seed on ((fixed_iff _).mp h)).val
      if test (some x) then [fun _ => u.encode x] else []
  else if test none then [fun _ _ => none] else []

theorem options_iff (ok : validUse u a) (obs : Observable u a test) (o : Outcome K V) :
    allowed u a test o ↔ ∃ p ∈ options u a test seed, ∃ b, extendsReport o (p b) := by
  unfold options
  split
  · rename_i on
    obtain ⟨valid,eq⟩ := ok on
    split
    · rename_i s h
      rw [pack_iff]
      constructor
      · intro w
        obtain ⟨x,v,e,t⟩ := w.1 on
        exact ⟨_,List.mem_map.mpr ⟨x,List.mem_filter.mpr ⟨(s.exact _ _ valid _).mpr v,t⟩,rfl⟩,e⟩
      · rintro ⟨r,m,e⟩
        obtain ⟨x,hit,rfl⟩ := List.mem_map.mp m
        obtain ⟨v,t⟩ := List.mem_filter.mp hit
        exact ⟨fun _ => ⟨x,(s.exact _ _ valid _).mp v,e,t⟩,fun off => False.elim (off on)⟩
    · rename_i h
      let x := seed on ((fixed_iff _).mp h)
      constructor
      · intro w
        obtain ⟨y,v,e,t⟩ := w.1 on
        have g := fixed_same _ ((fixed_iff _).mp h) _ _ _ _ valid v x.property
        rw [eq y _ v x.property g] at e
        rw [obs on y _ v x.property g] at t
        dsimp only
        rw [if_pos t]
        exact ⟨_,.head _,false,e⟩
      · rintro ⟨p,m,b,e⟩
        dsimp only at m
        split at m
        · rename_i t
          simp at m
          subst p
          exact ⟨fun _ => ⟨_,x.property,e,t⟩,fun off => False.elim (off on)⟩
        · contradiction
  · rename_i off
    cases t : test none <;> simp [allowed,off,t,extendsReport]

variable (uses : I → Use H R K V) (domain : Assessment H R → Prop)
  (keep : ∀ i, Option (Input (uses i)) → Bool)

theorem realize (o : Outcome K V) :
    (∀ i, allowed (uses i) a (keep i) o) ↔
      ∃ locals, Witness (RegistryModel.model uses domain) a (o,locals) ∧
        ∀ i, keep i (locals i) = true := by
  constructor
  · intro all
    letI := Classical.propDecidable
    let answers : (i : I) → Option (Input (uses i)) :=
      fun i => if h : (uses i).applies a then some ((all i).1 h).choose else none
    refine ⟨answers,⟨?_,?_⟩,?_⟩
    · intro i
      exact ⟨fun h => ⟨_,by simp only [answers,dif_pos h],((all i).1 h).choose_spec.1.1,
        ((all i).1 h).choose_spec.2.1⟩,fun h => by simp [answers,h]⟩
    · rintro _ _ _ ⟨i,n,c,f,rfl,rfl,on,rule,rfl⟩
      exact ⟨_,by simp only [answers,dif_pos on],((all i).1 on).choose_spec.1.2 n c f rule⟩
    · intro i
      dsimp only [answers]
      split
      · rename_i on
        exact ((all i).1 on).choose_spec.2.2
      · exact (all i).2 ‹_›
  · rintro ⟨locals,w,h⟩ i
    have t := h i
    constructor
    · intro on
      obtain ⟨x,eq,v,e⟩ := RegistryModel.projection _ _ _ _ w i on
      exact ⟨x,v,e,eq ▸ t⟩
    · intro off
      exact (w.1 i).2 off ▸ t

variable [DecidableEq I] [∀ k, DecidableEq (V k)] [∀ i, Decidable ((uses i).applies a)]
  (ids : List I) (keys : List K) (input : ∀ i, Evidence (uses i) a)

def search := PathSearch.search (vertices ids) keys
  (fun i => options (uses i) a (keep i) (input i)) ids

theorem search_iff (fallback : Outcome K V) (cover : ∀ i, i ∈ ids) (fields : ∀ k, k ∈ keys)
    (ok : ∀ i, validUse (uses i) a) (obs : ∀ i, Observable (uses i) a (keep i)) :
    search a uses keep ids keys input = true ↔
      ∃ out, Witness (RegistryModel.model uses domain) a out ∧ ∀ i, keep i (out.2 i) = true := by
  rw [search,PathSearch.search,PathSearch.visit_iff _ _ _ (vertices_all ids cover) fields]
  constructor
  · rintro ⟨c,m,_,no⟩
    obtain ⟨o,h⟩ := (exact_criterion _ fallback).mpr no
    obtain ⟨locals,w,t⟩ := (realize a uses domain keep o).mp
      (fun i => (options_iff _ _ _ _ (ok i) (obs i) o).mpr ⟨_,m i (cover i),h i⟩)
    exact ⟨(o,locals),w,t⟩
  · rintro ⟨⟨o,locals⟩,w,t⟩
    have l := (realize a uses domain keep o).mpr ⟨locals,w,t⟩
    obtain ⟨c,h⟩ := Classical.axiomOfChoice fun i =>
      (options_iff _ _ _ (input i) (ok i) (obs i) o).mp (l i)
    exact ⟨c,fun i _ => (h i).1,fun i no => False.elim (no (cover i)),
      sound _ o (fun i => (h i).2)⟩

inductive Verdict where
  | conflict
  | required
  | excluded
  | openBoth
  deriving DecidableEq, Repr

def classify : Bool → Bool → Verdict
  | false,false => .conflict
  | true,false => .required
  | false,true => .excluded
  | true,true => .openBoth

variable (j : I) (question : Option (Input (uses j)) → Bool)

def restrictTo (b : Bool) (i : I) (x : Option (Input (uses i))) : Bool :=
  if h : i = j then decide (question (h ▸ x) = b) else true

def query := classify
  (search a uses (restrictTo uses j question true) ids keys input)
  (search a uses (restrictTo uses j question false) ids keys input)

def Realized (b : Bool) :=
  ∃ out, Witness (RegistryModel.model uses domain) a out ∧ question (out.2 j) = b

variable (fallback : Outcome K V) (cover : ∀ i, i ∈ ids) (fields : ∀ k, k ∈ keys)
  (ok : ∀ i, validUse (uses i) a) (obs : Observable (uses j) a question)

theorem side (b : Bool) :
    search a uses (restrictTo uses j question b) ids keys input = true ↔
      Realized a uses domain j question b := by
  have invariant (i) : Observable (uses i) a (restrictTo uses j question b i) := by
    intro on x y w v eq
    by_cases h : i = j
    · subst i
      simp only [restrictTo,dif_pos rfl,obs on x y w v eq]
    · simp [restrictTo,h]
  rw [search_iff a uses domain _ ids keys input fallback cover fields ok invariant]
  constructor
  · rintro ⟨out,w,test⟩
    exact ⟨out,w,by simpa [restrictTo] using test j⟩
  · rintro ⟨out,w,test⟩
    refine ⟨out,w,?_⟩
    intro i
    by_cases h : i = j
    · subst i
      simp [restrictTo,test]
    · simp [restrictTo,h]

theorem verdict :
    let q := query a uses ids keys input j question
    let m := RegistryModel.model uses domain
    (q = .conflict ↔ ¬ ∃ out, Witness m a out) ∧
    (q = .required ↔ (∃ out, Witness m a out) ∧ ∀ out, Witness m a out → question (out.2 j) = true) ∧
    (q = .excluded ↔ (∃ out, Witness m a out) ∧ ∀ out, Witness m a out → question (out.2 j) = false) ∧
    (q = .openBoth ↔ Realized a uses domain j question true ∧ Realized a uses domain j question false) := by
  let m := RegistryModel.model uses domain
  let yes := Realized a uses domain j question true
  let no := Realized a uses domain j question false
  have exists_iff : (∃ out, Witness m a out) ↔ yes ∨ no := by
    constructor
    · rintro ⟨out,w⟩
      cases h : question (out.2 j)
      · exact .inr ⟨out,w,h⟩
      · exact .inl ⟨out,w,h⟩
    · rintro (⟨out,w,_⟩|⟨out,w,_⟩) <;> exact ⟨out,w⟩
  have all (b : Bool) : (∀ out, Witness m a out → question (out.2 j) = b) ↔
      ¬ Realized a uses domain j question (!b) := by
    constructor
    · rintro h ⟨out,w,t⟩
      rw [h out w] at t
      cases b <;> contradiction
    · intro h out w
      cases e : question (out.2 j) <;> cases b <;> first | rfl | exact False.elim (h ⟨out,w,e⟩)
  dsimp only [query]
  rw [exists_iff,all,all]
  have sides := side a uses domain ids keys input j question fallback cover fields ok obs
  simp only [yes,no,Bool.not_true,Bool.not_false]
  rw [← sides true,← sides false]
  cases search a uses (restrictTo uses j question true) ids keys input <;>
    cases search a uses (restrictTo uses j question false) ids keys input <;> decide

end Obligations.Audit.RegistryQueries
