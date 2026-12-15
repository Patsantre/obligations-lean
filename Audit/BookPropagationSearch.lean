import Audit.BookPropagationCheck
namespace Obligations.Audit.BookPropagation
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity LocalVariants BookReadings
variable {I C E H R K : Type} {V : K → Type}
variable [∀ k, DecidableEq (V k)]
variable (ids : List I) (keys : List K)
variable (rows : I → List (Report K V))

def checkRow (op : Merge K V) (i : I) :=
  let rest := prune ids keys rows (bound rows ids) i
  rest.all fun x => rest.all fun y => (rows i).any (mergeTest keys op x y)

def choicesAt (op : Merge K V) (i : I) :=
  if checkRow ids keys rows op i then [rows i] else (rows i).map (fun x => [x])

theorem checkRow_exact (is : ∀ i, i ∈ ids) (ks : ∀ k, k ∈ keys) (pref : Preference K V) (i : I) :
    checkRow ids keys rows pref.op i = true ↔ mergeable rows pref i := by
  have rest (x) : x ∈ prune ids keys rows (bound rows ids) i ↔
      x ∈ rows i ∧ respects (survives rows) x := by
    rw [prune_exact ids keys rows is ks]
    exact ⟨fun h => ⟨h.1,(final_row rows ids is i x h.1).mpr h.2⟩,
      fun h => ⟨h.1,(final_row rows ids is i x h.1).mp h.2⟩⟩
  simp only [checkRow,List.all_eq_true,List.any_eq_true,rest,merge_exact keys ks]
  exact ⟨fun h x m a y n b => h x ⟨m,a⟩ y ⟨n,b⟩,
    fun h x m y n => h x m.1 m.2 y n.1 n.2⟩

theorem choices_exact (is : ∀ i, i ∈ ids) (ks : ∀ k, k ∈ keys) (pref : Preference K V)
    (branch : I → List (Report K V)) :
    (∀ i, branch i ∈ choicesAt ids keys rows pref.op i) ↔ restricts rows pref branch := by
  apply forall_congr'
  intro i
  unfold choicesAt
  split
  · next h => simp [(checkRow_exact ids keys rows is ks pref i).mp h]
  next h =>
    have no := mt (checkRow_exact ids keys rows is ks pref i).mpr h
    simp [no,eq_comm]

variable [DecidableEq I] {X : Type}
def search (options : I → List X) (test : (I → X) → Bool) : List I → (I → X) → Bool
  | [], current => test current
  | i::tail,current => (options i).any fun x =>
      search options test tail (fun j => if j = i then x else current j)

theorem search_exact (options : I → List X) (test : (I → X) → Bool) (start : I → X) :
    search options test ids start = true ↔
      ∃ b, (∀ i ∈ ids, b i ∈ options i) ∧ (∀ i, i ∉ ids → b i = start i) ∧ test b = true := by
  induction ids generalizing start with
  | nil =>
    constructor
    · exact fun h => ⟨start,by simp,fun _ _ => rfl,h⟩
    rintro ⟨b,_,h,w⟩
    have eq : b = start := funext fun i => h i (by simp)
    exact eq ▸ w
  | cons i tail ih =>
    rw [search,List.any_eq_true]
    constructor
    · rintro ⟨x,hx,h⟩
      obtain ⟨b,m,keep,w⟩ := (ih _).mp h
      refine ⟨b,?_,?_,w⟩
      · intro j hit
        by_cases e : j ∈ tail
        · exact m j e
        have eq := (List.mem_cons.mp hit).resolve_right e
        subst j
        rw [keep i e,if_pos rfl]
        exact hx
      intro j off
      simp only [List.mem_cons,not_or] at off
      rw [keep j off.2,if_neg off.1]
    rintro ⟨b,m,keep,w⟩
    refine ⟨b i,m i (.head _),(ih _).mpr ⟨b,fun j h => m j (.tail _ h),?_,w⟩⟩
    intro j off
    split
    · next eq => rw [eq]
    next ne => exact keep j (by simp [off,ne])

end Obligations.Audit.BookPropagation
