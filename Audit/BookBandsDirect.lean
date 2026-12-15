import Audit.BookBandsPair
namespace Obligations.Audit.BookBands
open Surety.Deadline

open Surety
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]
  (t : Terms Id Party) (key : Id) (tr : Nat) (part : Component)
  (w : Window) (day : Nat) (m : Moment) (xs : List (Submission Id Party))

variable (u : Band) (certain : Bool) (i : Nat)
local notation "U" => protectedUnit t key tr part w day (some m)
local notation "S" => supports t key tr part w day (some m)
local notation "P" => protection t key tr part u w day

def direct (f : Submission Id Party) :=
  f.procedure = .ordinary .court ∨ f.procedure = .ordinary .suretyInsolvencyRegister ∨
    f.procedure = .ordinary .suretyLiquidationCommission

variable (f : Submission Id Party)

theorem term_weight (h : direct f) :
    accepts certain (weight w day (some m) true f) ↔ f.filedOn ≤ day ∧ f.filedOn ≤ w.last := by
  change accepts certain (f.procedure.weight w f.filedOn day) ↔ _
  rcases h with e|e|e <;> rw [e,Procedure.weight] <;> split <;>
    simp_all [accepts] <;> omega

def whenFiled (d : Nat) (order : Option Nat) :=
  if (false || decide (m.day < d)) = true then Weight.none
  else if d < m.day then Weight.confirmed
  else match order with
  | none => .needsAssessment
  | some n => if n < m.withinDay then .confirmed else if n = m.withinDay then .needsAssessment else .none

theorem at_cut (h : direct f) :
    weight w day (some m) false f = whenFiled m f.filedOn f.withinDay := by
  rcases f with ⟨_,_,_,_,_,_,_,_,p,_⟩
  simp only [direct] at h
  rcases h with rfl|rfl|rfl <;> rfl

theorem combined_support (h : direct f) (g : Submission Id Party) (hg : direct g)
    (a : S false certain i f) (b : S true certain i g) :
    (S false certain i f ∧ S true certain i f) ∨ (S false certain i g ∧ S true certain i g) := by
  have before := (term_weight w day m certain g hg).mp b.2.2
  by_cases order : f.filedOn ≤ g.filedOn
  · exact Or.inl ⟨a,a.1,a.2.1,(term_weight w day m certain f h).mpr
      ⟨Nat.le_trans order before.1,Nat.le_trans order before.2⟩⟩
  have e := a.2.2
  rw [at_cut _ _ _ _ h,whenFiled] at e
  have earlier : g.filedOn < m.day := by
    by_cases late : m.day < f.filedOn
    · simp [late,accepts] at e
    omega
  refine Or.inr ⟨⟨b.1,b.2.1,?_⟩,b⟩
  rw [at_cut _ _ _ _ hg,whenFiled,if_neg (by simp; omega),if_pos earlier]
  exact Or.inl rfl

theorem direct_exact (active : m.day ≤ day) (h : ∀ a ∈ xs, direct a) :
    U xs u certain i ↔ ∃ a ∈ xs, U [a] u certain i := by
  simp only [decomposition _ _ _ _ _ _ _ _ _ _ _ active,List.mem_cons,List.not_mem_nil,or_false,exists_eq_left]
  constructor
  · rintro ⟨hu,a,ha,e,live|⟨b,hb,p⟩⟩
    · exact ⟨a,ha,hu,e,Or.inl live⟩
    rcases combined_support t key tr part w day m certain i a (h a ha) b (h b hb) e p with
      ⟨x,y⟩|⟨x,y⟩
    · exact ⟨a,ha,hu,x,Or.inr y⟩
    exact ⟨b,hb,hu,x,Or.inr y⟩
  rintro ⟨a,ha,hu,e,live|p⟩
  · exact ⟨hu,a,ha,e,Or.inl live⟩
  exact ⟨hu,a,ha,e,Or.inr ⟨a,ha,p⟩⟩

end Obligations.Audit.BookBands
