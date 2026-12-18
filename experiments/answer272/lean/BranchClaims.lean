import BranchSupport
namespace Ledger.Branch
open Interest Allocation
set_option autoImplicit false
set_option maxHeartbeats 6000000

/-- P021. Обе трактовки допускаются ровно в непредпринимательской
паре без прямого разрешения. -/
def Allows (business other permission : Nat) (b : Bool) : Prop :=
  if permission = 1 ∨ other = 1 then b = true
  else business ≠ 1 ∨ b = false

theorem membership021 (x y l : Nat) (b : Bool) :
    Possible (if on l || on y then 1 else if on x then 0 else 2) b ↔ Allows x y l b := by
  cases b <;> simp [Possible,on,bit,Allows] <;> split <;> simp_all
  all_goals first | omega | (split <;> simp_all <;> omega)

theorem file021 (t : Time) (x y l pact : Nat) (r : Row) :
    Entries (factsP021 t x y l pact askP021) r ↔
    ∃ b, Allows x y l b ∧
      let active := b && on pact
      r = [put active 3,put active 7,bit (active && live t 7)] := by
  have small : (if on l || on y then 1 else if on x then 0 else 2) ≤ 2 := by
    split <;> try decide
    split <;> decide
  simp only [factsP021,Entries,openCase,all_versions _ small,singleton_iff,membership021]
  apply exists_congr
  intro b
  generalize (b && on pact) = act
  cases act <;> rfl

def Payment (c : Nat) (r : Row) : Prop :=
  ∃ x y, r = [x,y,60,bit (off y)] ∧ x+y=100 ∧ x ≤ c ∧ (y=0 ∨ x=c)
theorem pay_criterion (c : Nat) (r : Row) :
    r = solution [least c 100,balance 100 0,mark 60,tie 1 (fun x => .state (off x))] ↔
    Payment c r := by
  change r = [min c 100,100-min c 100,60,bit (off (100-min c 100))] ↔ _
  constructor
  · rintro rfl
    exact ⟨_,_,rfl,by omega,by omega,by omega⟩
  · rintro ⟨x,y,rfl,h1,h2,h3⟩
    have a : x = min c 100 := by omega
    have b : y = 100-min c 100 := by omega
    rw [a,b]

theorem file024 (t : Time) (who authority : Nat) (ha : authority ≤ 2) (r : Row) :
    Entries (factsP024 t who authority askP024) r ↔
    ∃ b, Possible authority b ∧ Payment
      (if who == 20 || b then put (live t 4) 100 else put (live t 6) 30 + put (live t 8) 70) r := by
  simp only [factsP024,Entries,openCase,all_versions _ ha,singleton_iff,pay_criterion]

theorem file059 (t : Time) (d c : Nat) (hd : d ≤ 2) (hc : c ≤ 1) (r : Row) :
    Entries (factsP059 t d c askP059) r ↔
    ∃ b, Possible d b ∧ r = [if b then 50 else 100,if c = 1 then 50 else 100,100] := by
  simp only [factsP059,Entries,openCase,all_versions _ hd,singleton_iff]
  apply exists_congr
  intro b
  have : c = 0 ∨ c = 1 := by omega
  rcases this with e|e <;> subst c <;> cases b <;> rfl

def classification (raised : Bool) (m : Nat) := if raised && off m then 2 else bit (on m)

theorem file093 (t : Time) (petition rare gain : Nat) (r : Row) :
    let raised := on petition && !(on rare && on gain)
    Entries (factsP093 t petition rare gain askP093) r ↔
      ∃ b, Possible (classification raised t.mode) b ∧
        let success := on petition && (!raised || b)
        r = [bit success,bit (off t.mode && raised),bit (!success)] := by
  simp only [factsP093,Entries,openCase,classification]
  generalize (on petition && !(on rare && on gain)) = raised
  generalize (on petition) = need
  have e : (off t.mode = true → on t.mode = false) := by simp [on,off];intro; omega
  generalize off t.mode = initial at e ⊢
  generalize on t.mode = statutory at e ⊢
  cases raised <;> cases need <;> cases initial <;> cases statutory <;>
    simp [both_bools,Possible,join_iff,singleton_iff,bit] at e ⊢ <;> first | contradiction | rfl | (rw [or_comm];rfl)

theorem file224 (t : Time) (later refund route : Nat)
    (range : route ≤ 2) (r : Row) :
    let pooled := 80+later-refund
    let separate := (80-refund)+later
    Entries (factsP224 t later refund route askP224) r ↔
      ∃ award, (route ≠ 2 ∧ award = pooled ∨ route ≠ 1 ∧ award = separate) ∧
        r = [pooled,separate,separate-pooled,award] := by
  have hrs : route = 0 ∨ route = 1 ∨ route = 2 := by omega
  rcases hrs with h|h|h <;> subst route <;>
    simp [factsP224,Entries,openCase,off,singleton_iff,join_iff]
  all_goals rfl

end Ledger.Branch
