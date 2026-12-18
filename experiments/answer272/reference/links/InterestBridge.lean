import CompareLaw
namespace After
open Ledger Ledger.Interest
set_option autoImplicit false
set_option maxHeartbeats 8000000

def oldInterest (a t d p : Nat) : Whole.Interest :=
  ⟨a == 1,if t = 2 then none else some (t == 1),d,p⟩

theorem in_versions (a t d p : Nat) (ht : t ≤ 2) (b : Bool) :
    b ∈ (oldInterest a t d p).versions ↔ Possible t b := by
  have choices : t = 0 ∨ t = 1 ∨ t = 2 := by omega
  rcases choices with h|h|h <;> subst t <;> cases b <;>
    simp [oldInterest,Whole.Interest.versions,Possible,bit]

theorem increment (a t d p : Nat) (b : Bool) :
    (oldInterest a t d p).increment b = Increment a d p b := by
  simp [oldInterest,Whole.Interest.increment,Increment,put,on,before,and_comm,and_assoc,and_left_comm]

theorem in_money (a t d p : Nat) (ht : t ≤ 2) :
    (oldInterest a t d p).integral = true ↔
    ∀ b, Possible t b → Increment a d p b % 100 = 0 := by
  simp only [Whole.Interest.integral,List.all_eq_true,beq_iff_eq,increment,
    in_versions _ _ _ _ ht]

theorem flag (a t d p : Nat) (ht : t ≤ 2) :
    (oldInterest a t d p).signal = if a = 1 then t else 0 := by
  have choices : t = 0 ∨ t = 1 ∨ t = 2 := by omega
  rcases choices with h|h|h <;> subst t <;>
    simp [oldInterest,Whole.Interest.signal]

theorem charge_and_net (a t d p : Nat) (ht : t ≤ 2) (b : Bool) (r : Row) :
    (oldInterest a t d p).fits b r = true ↔ Equations a t d p b r := by
  rcases r with _|⟨mark0,_|⟨charge,_|⟨net,_|⟨_,_⟩⟩⟩⟩
  all_goals simp [Whole.Interest.fits,Equations,flag _ _ _ _ ht,increment,
    show (oldInterest a t d p).paid = p from rfl,Nat.mul_comm 100]
  constructor
  · rintro ⟨⟨h1,h2⟩,h3⟩;exact ⟨_,_,⟨h1,rfl,rfl⟩,h2,h3⟩
  · rintro ⟨_,_,⟨h1,rfl,rfl⟩,h2,h3⟩;exact ⟨⟨h1,h2⟩,h3⟩

theorem same_scope219 (a t d p : Nat) (ha : a ≤ 1) (ht : t ≤ 2) :
    (Whole.charge a t d p = .ok (oldInterest a t d p).rule) ↔ Complete a t d p := by
  have typed : Whole.charge a t d p = (oldInterest a t d p).prepare := by
    simp [Whole.charge,oldInterest,show ¬a>1 by omega,show ¬t>2 by omega]
  rw [typed]
  simp only [Whole.Interest.prepare,show (oldInterest a t d p).paid = p from rfl,
    show (oldInterest a t d p).due = d from rfl,Complete,← in_money a t d p ht]
  cases (oldInterest a t d p).integral <;> simp <;> split <;> simp_all <;>
    first | omega | (split <;> simp_all <;> omega)

theorem agree219 (a t d p : Nat) (ha : a ≤ 1) (ht : t ≤ 2) (hc : Complete a t d p) :
    Agrees (expanded219 [1,4,0,4,0,0,a,t,d,p]) (oldInterest a t d p).rule := by
  let stamp := Time.mk 4 0 4 0 0
  have h := (precision stamp a t d p ht).mpr hc
  have gate : expanded219 [1,4,0,4,0,0,a,t,d,p] =
      openCase (refineFact t (Leaf a t d p)) askP219 := by
    rw [gate219 _ _ _ _ ha ht]
    simp only [stamp,factsP219] at h ⊢
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> try contradiction
    split <;> try contradiction
    rfl
  rw [gate]
  apply law _ (by rfl) _ (Whole.charge_prepared ((same_scope219 a t d p ha ht).mpr hc))
  · intro r
    simp only [openCase,Branch.Entries,all_versions _ ht,Has,Whole.Interest.rule,
      in_versions _ _ _ _ ht,charge_and_net _ _ _ _ ht]
    apply exists_congr
    intro b
    exact and_congr_right fun hb => leaf_iff _ _ _ _ b hc.2.2.1 (hc.2.2.2 b hb) r
  · exact fun r _ v => scalar 2 r v
end After
