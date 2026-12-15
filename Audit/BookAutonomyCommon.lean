import Audit.BookAutonomyLedger
namespace Obligations.Audit.BookAutonomy
open IndependentGuarantee IndependentGuarantee.Independence
variable {K P : Type} [DecidableEq K] [DecidableEq P]

variable {g : Terms K P} (yes no : List (Line g))
theorem membership (x : K) (xs : List K) : xs.contains x = true ↔ x ∈ xs := by
  induction xs with
  | nil => simp [List.contains]
  | cons a xs ih => simp [List.contains,List.elem] at *; cases e : x == a <;> simp_all

def explains (a : Option (Permission K P)) :=
  (∀ l ∈ yes, passes a l) ∧ (∀ n ∈ no, ¬ passes a n)

def candidate : Permission K P :=
  ⟨g.id,g.guarantor,g.beneficiary,after (required yes) no,.specified (required yes)⟩

def feasible :=
  (∀ n ∈ no, direct n = false) ∧
  ∀ l ∈ yes, direct l = false → after (required yes) no ≤ day l

theorem necessary (a : Option (Permission K P)) (h : explains yes no a) :
    feasible yes no := by
  constructor
  · intro n hn
    cases e : direct n
    · rfl
    exact False.elim (h.2 n hn ((passes_iff ..).mpr (.inl e)))
  intro l hl outside
  obtain ⟨p,hp,ap,_,early⟩ := ((passes_iff ..).mp (h.1 l hl)).resolve_left (by simp [outside])
  apply Nat.le_trans _ early
  rw [after_iff]
  intro n hn hk
  obtain ⟨m,hm,om,eq⟩ := (required_iff ..).mp hk
  obtain ⟨q,hq,_,scope,_⟩ := ((passes_iff ..).mp (h.1 m hm)).resolve_left (by simp [om])
  rw [hp,Option.some.injEq] at hq
  subst q
  apply Nat.lt_of_not_ge
  intro le
  exact h.2 n hn ((passes_iff ..).mpr (.inr ⟨p,hp,ap,eq ▸ scope,le⟩))

theorem sufficient (h : feasible yes no) :
    explains yes no (some (candidate yes no)) := by
  constructor
  · intro l hl
    apply (passes_iff ..).mpr
    cases e : direct l
    · have mem := (required_iff yes (key l)).mpr ⟨l,hl,e,rfl⟩
      exact .inr ⟨_,rfl,by simp [aligned,candidate],by simp [candidate,AssignedSetoff.permits,membership,mem],
        h.2 l hl e⟩
    exact .inl rfl
  intro n hn ok
  obtain ⟨p,hp,_,scope,le⟩ := ((passes_iff ..).mp ok).resolve_left (by simp [h.1 n hn])
  cases hp
  have mem : key n ∈ required yes := by simpa [candidate,AssignedSetoff.permits,membership] using scope
  exact Nat.not_lt_of_ge le ((after_iff _ _ _).mp (Nat.le_refl _) n hn mem)

theorem common_iff : (∃ a, explains yes no a) ↔ feasible yes no :=
  ⟨fun ⟨a,h⟩ => necessary yes no a h, fun h => ⟨_,sufficient yes no h⟩⟩

end Obligations.Audit.BookAutonomy
