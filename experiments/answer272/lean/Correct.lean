import Relation

/-! В этом модуле свидетели используются только в доказательствах.
Исполняемая проверка импортирует Relation, прямого доступа к ним нет. -/
namespace Ledger
set_option autoImplicit false
set_option maxHeartbeats 3000000

def witness : Term → Nat
  | .recorded n => n
  | .state b => bit b
  | .rest a b => a-b
  | .bound a b => min a b
  | .scale n k => n / (k+1)
  | .excess n k => n-k

theorem cell_iff (t : Term) (x : Nat) : fitsTerm t x = true ↔ x = witness t := by
  cases t with
  | scale n k =>
    simp only [fitsTerm,witness,Bool.and_eq_true,decide_eq_true_eq]
    rw [← Nat.le_div_iff_mul_le (Nat.succ_pos k),← Nat.div_lt_iff_lt_mul (Nat.succ_pos k)]
    exact ⟨fun ⟨a,b⟩ => Nat.le_antisymm a (Nat.lt_succ_iff.mp b),
      fun e => by subst x; exact ⟨Nat.le_refl _,Nat.lt_succ_self _⟩⟩
  | state b => cases b <;> simp [fitsTerm,witness,bit]
  | _ => simp [fitsTerm,witness] <;> omega

def completeLine : Pattern → Row → Row
  | [], _ => []
  | f::fs, p =>
    let v := witness (f p)
    v :: completeLine fs (p ++ [v])

theorem check_iff (fs : Pattern) (p r : Row) :
    checkRow fs p r = true ↔ r = completeLine fs p := by
  induction fs generalizing p r with
  | nil => cases r <;> simp [checkRow,completeLine]
  | cons f fs ih =>
    cases r with
    | nil => simp [checkRow,completeLine]
    | cons x xs =>
      simp only [checkRow,Bool.and_eq_true,cell_iff,ih,completeLine,List.cons.injEq]
      exact ⟨fun ⟨e,h⟩ => ⟨e,e ▸ h⟩,fun ⟨e,h⟩ => ⟨e,e.symm ▸ h⟩⟩

def solution (p : Pattern) := completeLine p []
theorem fits_iff (p : Pattern) (r : Row) : fits p r = true ↔ r = solution p :=
  check_iff ..
theorem one_per_leaf (p : Pattern) : ∃ r, fits p r = true ∧ ∀ t, fits p t = true → t = r :=
  ⟨solution p,(fits_iff ..).mpr rfl,fun _ => (fits_iff ..).mp⟩
theorem width (p : Pattern) (v : Row) : (completeLine p v).length = p.length := by
  induction p generalizing v with
  | nil => rfl
  | cons _ _ ih => simp [completeLine,ih]

def Licensed (m : Menu) (r : Row) := ∃ p ∈ m.all, fits p r = true
def Exact (m : Menu) (s : Sheet) := ∀ r, r ∈ s ↔ Licensed m r
def Consensus (m : Menu) (q : Ask) (u : View) := ∀ r, Licensed m r → q r = u
def image (m : Menu) := m.all.map solution

theorem unfolds (m : Menu) (r : Row) : Licensed m r ↔ r ∈ image m := by
  simp only [image,List.mem_map,Licensed,fits_iff]
  exact ⟨fun ⟨p,h,e⟩ => ⟨p,h,e.symm⟩,fun ⟨p,h,e⟩ => ⟨p,h,e.symm⟩⟩

theorem in_sum {α : Type} (x : α) (u v : List α) : x ∈ u ++ v ↔ x ∈ u ∨ x ∈ v := by
  induction u with
  | nil => simp
  | cons a u ih => simp [ih,or_assoc]

theorem join_iff (m n : Menu) (r : Row) :
    Licensed (join m n) r ↔ Licensed m r ∨ Licensed n r := by
  have h : (join m n).all = m.all ++ n.all := rfl
  simp only [Licensed,h,in_sum]
  constructor
  · rintro ⟨p,hp,ok⟩
    rcases hp with a|b
    · exact Or.inl ⟨p,a,ok⟩
    · exact Or.inr ⟨p,b,ok⟩
  · rintro (⟨p,hp,ok⟩|⟨p,hp,ok⟩)
    · exact ⟨p,Or.inl hp,ok⟩
    · exact ⟨p,Or.inr hp,ok⟩

theorem unknown_iff (f : Bool → Menu) (r : Row) :
    Licensed (refineFact 2 f) r ↔ Licensed (f false) r ∨ Licensed (f true) r :=
  join_iff ..

theorem criterion (m : Menu) (s : Sheet) : valid m s = true ↔ Exact m s := by
  simp only [valid,backed,branch,covers,List.all_eq_true,List.any_eq_true,Bool.and_eq_true]
  constructor
  · rintro ⟨b,c⟩ r
    refine ⟨b r,?_⟩
    rintro ⟨p,h,e⟩
    obtain ⟨t,ht,et⟩ := c p h
    rw [(fits_iff ..).mp e,← (fits_iff ..).mp et]
    exact ht
  · intro h
    refine ⟨fun r => (h r).mp,fun p hp => ?_⟩
    have e : fits p (solution p) = true := (fits_iff ..).mpr rfl
    exact ⟨_,(h _).mpr ⟨p,hp,e⟩,e⟩

theorem realized (m : Menu) : valid m (image m) = true :=
  (criterion ..).mpr fun r => (unfolds m r).symm
theorem available (m : Menu) : ∃ r, Licensed m r :=
  ⟨solution m.first,m.first,by simp [Menu.all],(fits_iff ..).mpr rfl⟩
theorem nonempty {m : Menu} {s : Sheet} (h : valid m s = true) : s ≠ [] := by
  obtain ⟨r,hr⟩ := available m
  have := ((criterion ..).mp h r).mpr hr
  rintro rfl
  contradiction

theorem membership (m : Menu) (s t : Sheet) (same : ∀ r, r ∈ s ↔ r ∈ t) :
    valid m s = true ↔ valid m t = true := by simp only [criterion,Exact,same]
theorem swap (m : Menu) (r t : Row) (s : Sheet) :
    valid m (r::t::s) = true ↔ valid m (t::r::s) = true := by
  apply membership
  simp [or_left_comm]
theorem duplicate (m : Menu) (r : Row) (s : Sheet) :
    valid m (r::r::s) = true ↔ valid m (r::s) = true := by
  apply membership
  simp

theorem read_iff (q : Ask) (s : Sheet) (u : View) (d : u ≠ .divided) :
    common q s = u ↔ (s = [] ∧ u = .unknown) ∨ (s ≠ [] ∧ ∀ r ∈ s, q r = u) := by
  cases s with
  | nil => simp [common,eq_comm]
  | cons r rs =>
    simp only [common,List.all_eq_true,decide_eq_true_eq]
    simp [List.mem_cons]
    split
    · rename_i same
      exact ⟨fun e => ⟨e,fun t ht => (same t ht).trans e⟩,fun e => e.1⟩
    · rename_i diff
      exact ⟨fun e => False.elim (d e.symm),fun e => False.elim
        (diff (fun t h => (e.2 t h).trans e.1.symm))⟩

theorem uniform {m : Menu} {s : Sheet} (h : valid m s = true) (q : Ask)
    (u : View) (d : u ≠ .divided) : common q s = u ↔ Consensus m q u := by
  rw [read_iff q s u d]
  simp only [nonempty h, false_and, false_or,ne_eq,not_false_eq_true,true_and,Consensus,
    (show ∀ r, r ∈ s ↔ Licensed m r from (criterion ..).mp h)]

theorem same_reading {m : Menu} {s t : Sheet} (hs : valid m s = true)
    (ht : valid m t = true) (q : Ask) : common q s = common q t := by
  by_cases d : common q s = .divided
  · by_cases e : common q t = .divided
    · exact d.trans e.symm
    · exact (uniform hs q _ e).mpr ((uniform ht q _ e).mp rfl)
  exact ((uniform ht q _ d).mpr ((uniform hs q _ d).mp rfl)).symm

def DocumentLaw (k : Guard) := ∀ v : Facts,
  (admissible (k v) = true ↔ ∃ s, accepts (k v) s = true) ∧
  (∀ m q b, k v = .ready m q b →
   (∀ s, accepts (k v) s = true ↔ Exact m s) ∧
   (∀ s u, answer (k v) s = some (.value u) ↔
      Exact m s ∧ Consensus m q (.value u)) ∧
   (∀ s t, accepts (k v) s = true → accepts (k v) t = true →
      (∀ r, r ∈ s ↔ r ∈ t) ∧ answer (k v) s = answer (k v) t))

theorem document (k : Guard) : DocumentLaw k := by
  intro v
  constructor
  · cases k v with
    | stop _ _ => simp [admissible,accepts]
    | ready m q b => exact ⟨fun _ => ⟨_,realized m⟩,fun _ => rfl⟩
  intro m q b h
  rw [h]
  refine ⟨criterion m,?_,?_⟩
  · intro s u
    cases hs : valid m s with
    | false =>
      have e : ¬ Exact m s := by simp [← criterion,hs]
      simp [answer,hs,e]
    | true => simp [answer,hs,uniform hs q (.value u) (by simp),(criterion ..).mp hs]
  · intro s t hs ht
    change valid m s = true at hs
    change valid m t = true at ht
    exact ⟨fun r => ((criterion ..).mp hs r).trans ((criterion ..).mp ht r).symm,
      by simp [answer,hs,ht,same_reading hs ht]⟩

theorem no_empty (g : Gate) : accepts g [] = false := by
  cases g with
  | stop _ _ => rfl
  | ready m q b => simp [accepts,valid,backed,covers,Menu.all]

theorem both_requested (i j : Nat) (s : Sheet) (a b : Nat) :
    common (inspectTwo i j) s = .value (.pair a b) ↔
    s ≠ [] ∧ ∀ r ∈ s, r.get? i = some a ∧ r.get? j = some b := by
  rw [read_iff _ _ _ (by simp)]
  rw [iff_false_intro (show View.value (.pair a b) ≠ .unknown by simp),and_false,false_or]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro r
  apply forall_congr'
  intro _
  unfold inspectTwo
  cases r.get? i <;> cases r.get? j <;> simp

end Ledger
