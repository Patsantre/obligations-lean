import Audit.AllocationSecurity

/- Для одной графы допускается интервал либо два отдельных значения.
Выбор по одной графе не должен менять множество значений по другой. -/
namespace Obligations.Audit.AllocationCoordinates
open AllocationSearch AllocationUses ReturnCapacity
variable {I J H R : Type}

inductive Rule where
  | interval (low high : Nat)
  | pair (left right : Nat)

def Rule.permits : Rule → Nat → Prop
  | .interval l h,n => l ≤ n ∧ n ≤ h
  | .pair a b,n => n = a ∨ n = b

theorem capture (test : J → Rule) (cap : Nat)
    (live : ∀ js : List J, js.length ≤ 3 → ∃ n, n ≤ cap ∧ ∀ j ∈ js, (test j).permits n) :
    ∃ js : List J, js.length ≤ 2 ∧
      ∀ n, n ≤ cap → (∀ j ∈ js, (test j).permits n) → ∀ j, (test j).permits n := by
  by_cases two : ∃ j a b, test j = .pair a b
  · obtain ⟨j,a,b,e⟩ := two
    by_cases left : ∀ k, (test k).permits a
    · by_cases right : ∀ k, (test k).permits b
      · refine ⟨[j],by simp,?_⟩
        intro n _ h
        have v := h j (.head _)
        rw [e] at v
        rcases v with rfl | rfl
        · exact left
        · exact right
      · obtain ⟨k,bad⟩ := Classical.not_forall.mp right
        refine ⟨[j,k],Nat.le_refl _,?_⟩
        intro n _ h
        have v := h j (.head _)
        rw [e] at v
        rcases v with rfl | rfl
        · exact left
        · exact False.elim (bad (h k (.tail _ (.head _))))
    · obtain ⟨k,bad⟩ := Classical.not_forall.mp left
      refine ⟨[j,k],Nat.le_refl _,?_⟩
      intro n _ h q
      obtain ⟨x,_,all⟩ := live [j,k,q] (Nat.le_refl _)
      have force (y) (u : (test j).permits y) (v : (test k).permits y) : y = b := by
        rw [e] at u
        exact Or.resolve_left u (fun eq => bad (eq ▸ v))
      have nx := (force n (h j (.head _)) (h k (.tail _ (.head _)))).trans
        (force x (all j (.head _)) (all k (.tail _ (.head _)))).symm
      rw [nx]
      exact all q (.tail _ (.tail _ (.head _)))
  by_cases populated : Nonempty J
  case neg => exact ⟨[],Nat.zero_le _,fun _ _ _ j => False.elim (populated ⟨j⟩)⟩
  obtain ⟨seed⟩ := populated
  have bounds (j) : ∃ l h, test j = .interval l h := by
    cases e : test j with
    | interval l h => exact ⟨l,h,rfl⟩
    | pair l h => exact False.elim (two ⟨j,l,h,e⟩)
  let l := fun j => (bounds j).choose
  let u := fun j => (bounds j).choose_spec.choose
  have eq (j) (n) : (test j).permits n ↔ l j ≤ n ∧ n ≤ u j := by
    rw [(bounds j).choose_spec.choose_spec]
    exact Iff.rfl
  have le (j) : l j ≤ cap := by
    obtain ⟨x,h,ok⟩ := live [j] (by simp)
    exact Nat.le_trans ((eq j x).mp (ok j (.head _))).1 h
  obtain ⟨a,ma⟩ := AllocationConflict.peak l seed cap le
  obtain ⟨b,mb⟩ := AllocationConflict.peak (fun j => cap - u j) seed cap (fun _ => Nat.sub_le ..)
  refine ⟨[a,b],Nat.le_refl _,?_⟩
  intro n hn h j
  have lo := ((eq a n).mp (h a (.head _))).1
  have hi := ((eq b n).mp (h b (.tail _ (.head _)))).2
  have q := mb j
  exact (eq j n).mpr ⟨Nat.le_trans (ma j) lo,by omega⟩

private theorem collect (p : I → List J → Prop)
    (mono : ∀ i js ks, (∀ j ∈ js, j ∈ ks) → p i js → p i ks)
    (ids : List I) (one : ∀ i ∈ ids, ∃ js, js.length ≤ 2 ∧ p i js) :
    ∃ js, js.length ≤ 2 * ids.length ∧ ∀ i ∈ ids, p i js := by
  induction ids with
  | nil => exact ⟨[],Nat.zero_le _,by simp⟩
  | cons i ids ih =>
    obtain ⟨js,len,h⟩ := one i (.head _)
    obtain ⟨ks,size,rest⟩ := ih (fun k m => one k (.tail _ m))
    refine ⟨js ++ ks,?_,?_⟩
    · simp only [List.length_append,List.length_cons]
      omega
    intro k m
    rcases List.mem_cons.mp m with rfl | m
    · exact mono _ js _ (fun _ n => List.mem_append_of_mem_left _ n) h
    · exact mono _ ks _ (fun _ n => List.mem_append_of_mem_right _ n) (rest k m)

variable (ids : List I) (total : Nat) (base : Bounds I) (a : Obligations.Consistency.Assessment H R)
    (uses : J → Use I H R)

def Describes (j : J) (test : I → Rule) :=
  ∀ x, Fits ids base x → sum x ids = total →
    (Allows ids (uses j) a x ↔ ∀ i ∈ ids, (test i).permits (x i))

def Together (js : List J) :=
  ∃ x, Fits ids base x ∧ sum x ids = total ∧ ∀ j ∈ js, Allows ids (uses j) a x

theorem constrained (P : (I → Nat) → Prop)
    (rep : ∀ j, ∃ test : I → Rule, ∀ x, Fits ids base x → P x →
      (Allows ids (uses j) a x ↔ ∀ i ∈ ids, (test i).permits (x i))) :
    (∃ x, Fits ids base x ∧ P x ∧ ∀ j, Allows ids (uses j) a x) ↔
      ∀ js : List J, js.length ≤ max 3 (2 * ids.length) →
        ∃ x, Fits ids base x ∧ P x ∧ ∀ j ∈ js, Allows ids (uses j) a x := by
  constructor
  · rintro ⟨x,b,t,h⟩ js _
    exact ⟨x,b,t,fun j _ => h j⟩
  intro small
  let test := fun i j => (rep j).choose i
  let good := fun i (js : List J) => ∀ n, n ≤ base.high i →
    (∀ j ∈ js, (test i j).permits n) → ∀ j, (test i j).permits n
  have one (i) (m : i ∈ ids) : ∃ js, js.length ≤ 2 ∧ good i js := by
    apply capture (test i) (base.high i)
    intro js len
    obtain ⟨x,b,t,h⟩ := small js (by omega)
    exact ⟨x i,(b i m).2,fun j mem => ((rep j).choose_spec x b t).mp (h j mem) i m⟩
  have mono : ∀ i js ks, (∀ j ∈ js, j ∈ ks) → good i js → good i ks := by
    intro i js ks incl h n le ok
    exact h n le (fun j m => ok j (incl j m))
  obtain ⟨js,len,all⟩ := collect good mono ids one
  obtain ⟨x,b,t,h⟩ := small js (by omega)
  refine ⟨x,b,t,?_⟩
  intro j
  apply ((rep j).choose_spec x b t).mpr
  intro i m
  exact all i m (x i) (b i m).2 (fun k n => ((rep k).choose_spec x b t).mp (h k n) i m) j

theorem finite_test (rep : ∀ j, ∃ test, Describes ids total base a uses j test) :
    (∃ x, Joint ids total base a uses x) ↔
      ∀ js : List J, js.length ≤ max 3 (2 * ids.length) → Together ids total base a uses js := by
  exact constrained ids base a uses (fun x => sum x ids = total) rep

theorem conflict (rep : ∀ j, ∃ test, Describes ids total base a uses j test)
    (bad : ¬∃ x, Joint ids total base a uses x) :
    ∃ js : List J, js.length ≤ max 3 (2 * ids.length) ∧ ¬Together ids total base a uses js := by
  obtain ⟨js,h⟩ := Classical.not_forall.mp (fun all => bad ((finite_test _ _ _ _ _ rep).mpr all))
  exact ⟨js,Classical.byContradiction (fun n => h (fun le => False.elim (n le))),fun ok => h (fun _ => ok)⟩

end Obligations.Audit.AllocationCoordinates
