import Audit.BookAccessoryBasis
namespace Obligations.Audit.BookAccessory
open Security
variable {K P W : Type} [DecidableEq K] {n : Nat}

open PluralObligation
open BookMatrix (fill fill_spec plus minus)
variable (p : Position K P) (instruments : Fin n → Instrument K)

/-- Only recoveries earmarked for the same principal enter this ledger. -/
def permitted (m : Method) := match m with
  | .surety | .pledge | .retention | .securityPayment => true
  | _ => false

def capacity (i : Instrument K) :=
  if permitted i.method then match i.backing p with
    | .accessory _ a => min a p.due
    | _ => 0
  else 0

def fits (x : Fin n → Nat) :=
  (∀ i, x i ≤ capacity p (instruments i)) ∧ sumMembers n x ≤ p.due

def ceiling := min p.due (sumMembers n (fun i => capacity p (instruments i)))

theorem achievable (k : Nat) :
    (∃ x, fits p instruments x ∧ sumMembers n x = k) ↔ k ≤ ceiling p instruments := by
  constructor
  · rintro ⟨x,⟨a,b⟩,rfl⟩
    exact Nat.le_min.mpr ⟨b,RecourseAllocation.sum_le _ _ a⟩
  intro h
  obtain ⟨bound,e⟩ := fill_spec (fun i => capacity p (instruments i)) k
  unfold ceiling at h
  rw [Nat.min_eq_left (by omega)] at e
  exact ⟨_,⟨bound,by rw [e]; omega⟩,e⟩

def netCaps (x : Fin n → Nat) (i : Fin n) := capacity p (instruments i) - x i

theorem extend (x : Fin n → Nat) (valid : fits p instruments x) (q : Nat) :
    (∃ y, fits p instruments (fun i => x i + y i) ∧ sumMembers n y = q) ↔
      sumMembers n x + q ≤ ceiling p instruments := by
  constructor
  · rintro ⟨y,h,rfl⟩
    exact (achievable _ _ _).mp ⟨_,h,plus x y⟩
  intro h
  have room := minus (fun i => capacity p (instruments i)) x valid.1
  change sumMembers n (netCaps p instruments x) + _ = _ at room
  unfold ceiling at h
  obtain ⟨bound,e⟩ := fill_spec (netCaps p instruments x) q
  rw [Nat.min_eq_left (by omega)] at e
  refine ⟨_,⟨?_,?_⟩,e⟩
  · intro i
    have u := bound i
    have v := valid.1 i
    change x i + fill n (netCaps p instruments x) q i ≤ _
    change fill n (netCaps p instruments x) q i ≤ capacity p (instruments i) - x i at u
    omega
  rw [plus x,e]
  omega

theorem discharge (x : Fin n → Nat) (h : fits p instruments x) :
    (p.balance - sumMembers n x) + sumMembers n x = p.balance ∧
    (p.balance - sumMembers n x = 0 ↔ p.due = p.balance ∧ sumMembers n x = p.due) := by
  have a := h.2
  have b := p.withinBalance
  omega

theorem invalid (i : Instrument K) (h : i.effective = false) :
    capacity p i = 0 := by
  simp [capacity,Instrument.backing,Instrument.recognizes,h]

end Obligations.Audit.BookAccessory
