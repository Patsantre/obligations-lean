import Facts

/-! Свидетели в этом модуле служат только доказательству существования
и единственности на каждую версию. Проверка из Facts их не вызывает. -/
namespace Whole
set_option autoImplicit false
set_option maxHeartbeats 8000000

def Regular (a : Rule) := a.branches ≠ [] ∧ Total a ∧ Functional a

theorem Regular.criterion {a : Rule} (reg : Regular a) (s : Sheet) :
    valid a s = true ↔ Exact a s :=
  Whole.criterion reg.1 reg.2.1 reg.2.2 s

theorem Regular.exists_valid {a : Rule} (reg : Regular a) : ∃ s, valid a s = true :=
  exists_sheet reg.1 reg.2.1

theorem Regular.unique {a : Rule} (reg : Regular a) {s t : Sheet}
    (hs : valid a s = true) (ht : valid a t = true) :
    (∀ r, r ∈ s ↔ r ∈ t) ∧ common a.see s = common a.see t :=
  ⟨same_set reg.2.2 hs ht,same_reading reg.2.2 hs ht⟩

theorem regular_of_graph {a : Rule} (f : Bool → Row) (h : a.branches ≠ [])
    (link : ∀ b ∈ a.branches, ∀ r, a.fits b r = true ↔ r = f b) :
    Regular a := by
  refine ⟨h,fun b hb => ⟨f b,(link _ hb _).mpr rfl⟩,?_⟩
  intro b hb r t hr ht
  exact ((link b hb _).mp hr).trans ((link b hb _).mp ht).symm

namespace Interest

theorem inhabit (f : Interest) : f.versions ≠ [] := by
  simp only [versions]
  cases f.business <;> simp

def witness (f : Interest) (b : Bool) : Row :=
  let g := 200 + f.increment b / 100
  [f.signal,g,g-f.paid]

theorem constraints (f : Interest) (b : Bool) (bound : f.paid ≤ 100) (r : Row) :
    f.fits b r = true ↔ f.increment b % 100 = 0 ∧ r = f.witness b := by
  rcases r with _|⟨k,_|⟨g,_|⟨n,_|⟨z,l⟩⟩⟩⟩
  all_goals simp [fits,witness]
  omega

theorem possible (f : Interest) (bound : f.paid ≤ 100) :
    f.integral = true ↔ Total f.rule := by
  simp only [integral,List.all_eq_true,beq_iff_eq,Total,rule,constraints f _ bound]
  constructor
  · intro h b e; exact ⟨_,h b e,rfl⟩
  · intro h b e
    obtain ⟨_,ht,_⟩ := h b e
    exact ht

theorem regular (f : Interest) (bound : f.paid ≤ 100) (money : f.integral = true) :
    Regular f.rule := by
  apply regular_of_graph (a:=f.rule) f.witness (inhabit f)
  intro b hb r
  change f.fits b r = true ↔ _
  have h := (List.all_eq_true.mp money) b hb
  rw [constraints f b bound, and_iff_right (eq_of_beq h)]

theorem precisionGap (f : Interest) (bound : f.paid ≤ 100) (money : f.integral = false) :
    ¬ ∃ s, valid f.rule s = true := by
  rintro ⟨s,h⟩
  have total : Total f.rule := by
    intro b hb
    obtain ⟨r,_,e⟩ := ((valid_iff ..).mp h).2.2 b hb
    exact ⟨r,e⟩
  rw [(possible f bound).mpr total] at money
  contradiction

theorem admitted {f : Interest} {a : Rule} (h : f.prepare = .ok a) :
    Regular a := by
  unfold prepare at h
  split at h
  · contradiction
  split at h
  · contradiction
  rename_i hl
  split at h
  · contradiction
  rename_i hm
  injection h with e
  rw [← e]
  exact regular f (by omega) (by simpa using hm)

theorem both (f : Interest) (b : f.business = none) (money : f.integral = true)
    (bound : f.paid ≤ 100) (s : Sheet) : valid f.rule s = true ↔
      (∀ r, r ∈ s ↔ r = f.witness false ∨ r = f.witness true) := by
  rw [(regular f bound money).criterion]
  have branch (v : Bool) : f.increment v % 100 = 0 :=
    eq_of_beq (List.all_eq_true.mp money v (by cases v <;> simp [versions,b]))
  have choice (r : Row) : (∃ v, r = f.witness v) ↔ r = f.witness false ∨ r = f.witness true := by
    constructor
    · rintro ⟨(_|_),e⟩
      · exact Or.inl e
      · exact Or.inr e
    · rintro (e|e)
      · exact ⟨false,e⟩
      · exact ⟨true,e⟩
  simp [Exact,rule,versions,b,constraints f _ bound,branch,choice]

end Interest

namespace Transfer

theorem author (t : Transfer) (law : t.mode = .author) :
    t.barred = false ↔ t.basis < t.service ∧ t.opens ≤ t.service ∧
      t.opens ≤ t.declaration ∧ (t.due = 0 ∨ (t.due < t.service ∧ t.due ≤ t.declaration)) := by
  simp [barred,law,show (Reading.author == .author) = true from rfl,
    show (Reading.author != .other) = true from rfl]
  omega

theorem inclusive (t : Transfer) (law : t.mode = .inclusive) :
    t.barred = false ↔ t.basis ≤ t.service ∧ t.opens ≤ t.service ∧
      t.opens ≤ t.declaration ∧ (t.due = 0 ∨ (t.due < t.service ∧ t.due ≤ t.declaration)) := by
  simp [barred,law,show (Reading.inclusive == .author) = false from rfl,
    show (Reading.inclusive != .other) = true from rfl]
  omega

theorem other (t : Transfer) (law : t.mode = .other) :
    t.barred = false ↔ t.basis ≤ t.service ∧ t.opens ≤ t.declaration ∧
      (t.due = 0 ∨ t.due ≤ t.declaration) := by
  simp [barred,law,show (Reading.other == .author) = false from rfl,
    show (Reading.other != .other) = false from rfl]
  omega

def accounting (avail : Bool) (u : Nat) : Row :=
  let n := if u = 0 then 0 else 1
  [1,60,u,100-10-60,60-u,(if avail then 50 else 0)-u,100-10-u,n,2*n]

theorem posting (avail b : Bool) (r : Row) :
    ledger avail b r = true ↔ r = accounting avail (if b || !avail then 0 else 40) := by
  rcases r with _|⟨m,_|⟨p,_|⟨u,_|⟨c,_|⟨t,_|⟨a,_|⟨f,_|⟨e,_|⟨l,_|⟨more,tail⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals simp only [ledger,accounting] <;> try simp
  cases avail <;> cases b <;> simp [binds] <;> split <;> omega

theorem regular (t : Transfer) : Regular t.rule :=
  regular_of_graph (fun _ => accounting t.available (if t.barred || !t.available then 0 else 40))
    (by simp [rule]) (fun _ _ r => posting _ _ r)

theorem admitted {t : Transfer} {a : Rule} (h : t.prepare = .ok a) :
    Regular a := by
  unfold prepare at h
  split at h
  · contradiction
  split at h
  · contradiction
  injection h with e
  rw [← e]
  exact regular t

theorem sole (t : Transfer) (s : Sheet) (ok : valid t.rule s = true) :
    common t.rule.see s = some (if t.barred || !t.available then 60 else 20) := by
  apply (known_iff ok (regular t).2.2 _).mpr
  intro b _ r h
  rw [(posting _ _ _).mp h]
  cases t.barred <;> cases t.available <;> rfl
end Transfer
end Whole
