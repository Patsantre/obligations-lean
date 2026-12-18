import Init

/-!
Проверяются две стороны отношения «допустимая версия фактов обосновывает
строку». Один и тот же результат может покрывать несколько версий.
Условия применимости строятся до передачи предлагаемой ведомости.
-/
namespace Whole
set_option autoImplicit false

abbrev Row := List Nat
abbrev Sheet := List Row

/-- В пяти задачах достаточно одной или двух версий. Для единственной
версии используется false. Это не дополнительное условие договора. -/
structure Rule where
  branches : List Bool
  fits : Bool → Row → Bool
  see : Row → Option Nat

def backed (a : Rule) (s : Sheet) :=
  s.all (fun r => a.branches.any fun b => a.fits b r)

def covers (a : Rule) (s : Sheet) :=
  a.branches.all (fun b => s.any fun r => a.fits b r)

def valid (a : Rule) (s : Sheet) :=
  !a.branches.isEmpty && backed a s && covers a s

def Supported (a : Rule) (s : Sheet) : Prop :=
  ∀ r ∈ s, ∃ b ∈ a.branches, a.fits b r = true
def Complete (a : Rule) (s : Sheet) : Prop :=
  ∀ b ∈ a.branches, ∃ r ∈ s, a.fits b r = true
def Exact (a : Rule) (s : Sheet) : Prop :=
  ∀ r, r ∈ s ↔ ∃ b ∈ a.branches, a.fits b r = true
def Total (a : Rule) : Prop :=
  ∀ b ∈ a.branches, ∃ r, a.fits b r = true
def Functional (a : Rule) : Prop :=
  ∀ b ∈ a.branches, ∀ r t, a.fits b r = true → a.fits b t = true → r = t

theorem backed_iff (a : Rule) (s : Sheet) : backed a s = true ↔ Supported a s := by
  simp only [backed, Supported, List.all_eq_true, List.any_eq_true]
theorem covers_iff (a : Rule) (s : Sheet) : covers a s = true ↔ Complete a s := by
  simp only [covers, Complete, List.all_eq_true, List.any_eq_true]

theorem valid_iff (a : Rule) (s : Sheet) :
    valid a s = true ↔ a.branches ≠ [] ∧ Supported a s ∧ Complete a s := by
  have h : (!a.branches.isEmpty) = true ↔ a.branches ≠ [] := by
    cases a.branches <;> simp [List.isEmpty]
  rw [valid,Bool.and_eq_true,Bool.and_eq_true,h,backed_iff,covers_iff,and_assoc]

theorem nonempty {a : Rule} {s : Sheet} (ok : valid a s = true) : s ≠ [] := by
  obtain ⟨ha,_,c⟩ := (valid_iff ..).mp ok
  cases eq : a.branches with
  | nil => exact False.elim (ha eq)
  | cons b bs =>
    obtain ⟨_,mem,_⟩ := c b (by simp [eq])
    rintro rfl
    contradiction

/-- Без единственности в пределах одной версии проверка её наличия
может пропустить ещё одну строку этой же версии. -/
theorem exact_of_valid {a : Rule} {s : Sheet} (one : Functional a) (ok : valid a s = true) :
    Exact a s := by
  obtain ⟨_,b,c⟩ := (valid_iff ..).mp ok
  intro r
  refine ⟨b r, ?_⟩
  rintro ⟨k,hk,hr⟩
  obtain ⟨t,ht,h⟩ := c k hk
  rw [one k hk r t hr h]
  exact ht

theorem criterion {a : Rule} (inh : a.branches ≠ []) (total : Total a)
    (one : Functional a) (s : Sheet) : valid a s = true ↔ Exact a s := by
  refine ⟨exact_of_valid one, fun e => (valid_iff ..).mpr ⟨inh,fun r => (e r).mp,?_⟩⟩
  intro k hk
  obtain ⟨r,h⟩ := total k hk
  exact ⟨r,(e r).mpr ⟨k,hk,h⟩,h⟩

/-- Конструктивное существование в логическом смысле. Для проверки
переданной ведомости этот свидетель не требуется. -/
theorem exists_sheet {a : Rule} (inh : a.branches ≠ []) (h : Total a) :
    ∃ s, valid a s = true := by
  have step : ∀ bs : List Bool, (∀ b ∈ bs, b ∈ a.branches) →
      ∃ s : Sheet, Supported a s ∧ (∀ b ∈ bs, ∃ r ∈ s, a.fits b r = true) := by
    intro bs
    induction bs with
    | nil => exact fun _ => ⟨[],by simp [Supported],by simp⟩
    | cons b bs ih =>
      intro sub
      have hb := sub b (by simp)
      obtain ⟨r,hr⟩ := h b hb
      obtain ⟨s,hs,hc⟩ := ih (fun x e => sub x (List.mem_cons_of_mem _ e))
      refine ⟨r::s,?_,?_⟩
      · intro t ht
        rcases List.mem_cons.mp ht with rfl|ht
        · exact ⟨b,hb,hr⟩
        · exact hs _ ht
      · intro k hk
        rcases List.mem_cons.mp hk with rfl|hk
        · exact ⟨r,by simp,hr⟩
        · obtain ⟨t,ht,u⟩ := hc k hk
          exact ⟨t,List.mem_cons_of_mem _ ht,u⟩
  obtain ⟨s,sound,all⟩ := step a.branches (fun _ h => h)
  exact ⟨s,(valid_iff ..).mpr ⟨inh,sound,all⟩⟩

theorem same_set {a : Rule} {s t : Sheet} (one : Functional a)
    (hs : valid a s = true) (ht : valid a t = true) : ∀ r, r ∈ s ↔ r ∈ t :=
  fun r => (exact_of_valid one hs r).trans (exact_of_valid one ht r).symm

theorem membership (a : Rule) (s t : Sheet) (same : ∀ r, r ∈ s ↔ r ∈ t) :
    valid a s = true ↔ valid a t = true := by
  simp only [valid_iff,Supported,Complete,same]

theorem swap (a : Rule) (r t : Row) (rs : Sheet) :
    valid a (r::t::rs) = true ↔ valid a (t::r::rs) = true := by
  apply membership
  simp [or_left_comm]

theorem duplicate (a : Rule) (r : Row) (rs : Sheet) :
    valid a (r::r::rs) = true ↔ valid a (r::rs) = true := by
  apply membership
  simp

/-- Внутри допустимой ведомости читаем только одно общее определённое
значение. В частности [0] и отсутствие значения различаются. -/
def common (see : Row → Option Nat) : Sheet → Option Nat
  | [] => none
  | r::rs => if rs.all (fun t => see t == see r) then see r else none

theorem common_iff (see : Row → Option Nat) (s : Sheet) (v : Nat) :
    common see s = some v ↔ s ≠ [] ∧ ∀ r ∈ s, see r = some v := by
  cases s with
  | nil => simp [common]
  | cons r rs =>
    rw [common]
    rw [and_iff_right (show r::rs ≠ [] by simp)]
    simp only [List.all_eq_true,beq_iff_eq,List.mem_cons]
    split
    · rename_i same
      exact ⟨fun hr t ht => by rcases ht with rfl|ht; exact hr; exact (same _ ht).trans hr,
        fun h => h r (Or.inl rfl)⟩
    · rename_i diff
      constructor
      · intro h; contradiction
      · intro h
        exact False.elim (diff (fun t ht => (h t (Or.inr ht)).trans (h r (Or.inl rfl)).symm))

theorem known_iff {a : Rule} {s : Sheet} (ok : valid a s = true) (one : Functional a) (v : Nat) :
    common a.see s = some v ↔
      ∀ b ∈ a.branches, ∀ r, a.fits b r = true → a.see r = some v := by
  rw [common_iff]
  have h := exact_of_valid one ok
  refine ⟨fun u b hb r e => u.2 r ((h r).mpr ⟨b,hb,e⟩),fun u => ⟨nonempty ok,?_⟩⟩
  intro r hr
  obtain ⟨b,hb,e⟩ := (h r).mp hr
  exact u b hb r e

theorem same_reading {a : Rule} {s t : Sheet} (one : Functional a)
    (hs : valid a s = true) (ht : valid a t = true) :
    common a.see s = common a.see t := by
  have h : ∀ v, common a.see s = some v ↔ common a.see t = some v :=
    fun v => (known_iff hs one v).trans (known_iff ht one v).symm
  cases a1 : common a.see s <;> cases a2 : common a.see t
  · rfl
  · exact (a1.symm.trans ((h _).mpr a2))
  · exact ((h _).mp a1).symm.trans a2
  · exact ((h _).mp a1).symm.trans a2

end Whole
