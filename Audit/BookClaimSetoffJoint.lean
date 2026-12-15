import Audit.BookClaimSetoffCase
namespace Obligations.Audit.BookClaimSetoffJoint
open BookClaimRationalOrder BookClaimSetoff BookClaimSetoffCredit
open BookClaimSetoffCase
open AssignedSetoff (Reading)
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

variable (s : Timing) (law pact : Option Bool) (r : Reading)
def banned := r = .sarbash2016 ∨ (r = .inclusive322 ∧ s = .maturity) ∨
  law = some true ∨ pact = some true
def unresolved := law = none ∨ pact = none
def enabled := ¬ banned s law pact r ∧ ¬ unresolved law pact

theorem one (q : Nat) :
    posted s law pact r = .ok q ↔
      (q = 0 ∧ banned s law pact r) ∨ (q = 1 ∧ enabled s law pact r) := by
  have eq : posted s law pact r = .ok q ↔ (posted s law pact r).toOption = some q := by
    cases posted s law pact r <;> simp [Except.toOption]
  rw [eq,verify,decision]
  unfold enabled banned unresolved
  split
  · rename_i h
    simp [h,eq_comm]
  rename_i h
  split <;> rename_i g <;> simp [h,g,eq_comm]

variable (t : Trial data)
def outcome (q used : Nat) (done : Bool) :=
  posted s law pact r = .ok q ∧ allowable t q 1 used ∧
  (t.last.held.first + (t.last.acquired-used) = 0 ↔ done = true)

theorem classify (q used : Nat) (done : Bool) :
    outcome s law pact r t q used done ↔
      ((q = 0 ∧ banned s law pact r) ∨ (q = 1 ∧ enabled s law pact r)) ∧
      used = t.k*q ∧ (done = true ↔ q = 1 ∧ t.z = t.k*29) := by
  rw [outcome,one]
  apply and_congr_right
  intro h
  have le : q ≤ 1 := h.elim (fun v => by rw [v.1];decide) (fun v => Nat.le_of_eq v.1)
  have eq : credit t q 1 = t.k*q := by
    obtain ⟨_,_,b,c⟩ := balances t
    have l := Nat.mul_le_mul_left t.k le
    simp only [credit,BookOffset.posting]
    omega
  rw [maximal,eq]
  apply and_congr_right
  intro same
  rw [same,←eq,Nat.add_eq_zero_iff]
  rw [←BookClaimSetoffCase.extinction t q le]
  exact ⟨Iff.symm,Iff.symm⟩

theorem gap :
    (¬ ∃ t : Trial data, ∃ q u x, outcome s law pact r t q u x) ↔
    ¬ banned s law pact r ∧ unresolved law pact := by
  obtain ⟨t,f⟩ := obtainAt data 0 (by decide) (by decide)
  have no : t.z ≠ t.k*29 := by
    have p := t.pos
    unfold Trial.fixed at f
    omega
  constructor
  · intro missing
    have h : ¬ banned s law pact r :=
      fun v => missing ⟨t,0,_,false,(classify ..).mpr ⟨.inl ⟨rfl,v⟩,rfl,by simp⟩⟩
    refine ⟨h,?_⟩
    apply Classical.byContradiction
    intro proved
    exact missing ⟨t,1,_,false,(classify ..).mpr ⟨.inr ⟨rfl,h,proved⟩,rfl,by simp [no]⟩⟩
  rintro ⟨h,g⟩ ⟨t,q,u,x,v⟩
  exact ((classify ..).mp v).1.elim (fun a => h a.2) (fun a => a.2.2 g)

theorem canClose :
    (∃ t : Trial data, ∃ q u, outcome s law pact r t q u true) ↔ enabled s law pact r := by
  constructor
  · rintro ⟨t,q,u,v⟩
    obtain ⟨p,_,w⟩ := (classify ..).mp v
    obtain ⟨rfl,_⟩ := w.mp rfl
    exact (p.resolve_left (by simp)).2
  intro ok
  obtain ⟨t,f⟩ := obtainAt data 29 (by decide) (by decide)
  exact ⟨t,1,_,(classify ..).mpr ⟨.inr ⟨rfl,ok⟩,rfl,by simp [show t.z = t.k*29 from f]⟩⟩

end Obligations.Audit.BookClaimSetoffJoint
