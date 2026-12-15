import Audit.BookClaimChannelsTests
namespace Obligations.Audit.BookClaimMixed
open BookClaimDivision BookClaimJournal
open BookClaimChannels (State legal finish)
open BookClaimCession (original direct deal Letter)
open BookPointLinks (Receipt paid)
open BookClaimPartial (supported early)
open BookClaimChannelsAccount (informed)
open PaymentAllocation (Amounts)
set_option maxHeartbeats 4000000

def prior (buyer : String) (n : Letter) (rs : List Row) :=
  ∀ r ∈ rs, n.state (deal buyer) r.money.whenPaid = .ok .absent ∧ original r.money = true

def valid (b : Amounts) (a z : Nat) (xs : List Line) :=
  z ≤ (sums xs).share.first ∧ z ≤ a ∧ (sums xs).share.first ≤ b.first-a+z

def cut (b : Amounts) (a z : Nat) (xs : List Line) : State :=
  ⟨⟨b.first-a+z-(sums xs).share.first,(final b xs).second⟩,a-z⟩

def slips (rs us : List Row) (xs ys : List Line) := portions rs xs ++ portions us ys

theorem plus (p : Receipt → Bool) (rs us : List Receipt) :
    paid p (rs ++ us) = paid p rs + paid p us := by
  induction rs with
  | nil => simp [paid]
  | cons r rs ih => simp [paid,ih,Nat.add_assoc]

variable (buyer : String) (n : Letter) (b : Amounts) (rs : List Row) (xs : List Line)
theorem before (h : follows b rs xs) (v : prior buyer n rs) :
    (∀ p ∈ portions rs xs, supported buyer n p = true) ∧
    paid (early buyer n) (portions rs xs) = (sums xs).share.first ∧
    paid original (portions rs xs) = (sums xs).share.first ∧
    paid direct (portions rs xs) = 0 := by
  induction rs generalizing b xs with
  | nil => cases xs <;> first | exact ⟨by simp [portions],rfl,rfl,rfl⟩ | contradiction
  | cons r rs ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      obtain ⟨a,c⟩ := v r (List.mem_cons_self ..)
      obtain ⟨g,i,j,k⟩ := ih _ _ h.2 (fun q u => v q (List.mem_cons_of_mem _ u))
      let p := {r.money with amount := x.share.first}
      have s : supported buyer n p = true := by
        change supported buyer n r.money = true
        simp [supported,a,c]
      have e : early buyer n p = true := by
        change early buyer n r.money = true
        simp [early,a,c]
      have o : original p = true := c
      have d : direct p = false := by simp [direct,o]
      rw [portions,List.forall_mem_cons,paid,paid,paid]
      simp only [s,e,o,d,g,i,j,k,sums,if_true,Bool.false_eq_true,if_false,Nat.zero_add,and_self]
      exact ⟨⟨trivial,g⟩,trivial⟩

theorem join (us : List Row) (ys : List Line) (h : follows b rs xs) (v : prior buyer n rs)
    (w : informed buyer n us) :
    (∀ p ∈ slips rs us xs ys, supported buyer n p = true) ∧
    paid (early buyer n) (slips rs us xs ys) = (sums xs).share.first ∧
    paid original (slips rs us xs ys) = (sums xs).share.first + paid original (portions us ys) ∧
    paid direct (slips rs us xs ys) = paid direct (portions us ys) := by
  obtain ⟨g,i,j,k⟩ := before buyer n b rs xs h v
  obtain ⟨u,t⟩ := BookClaimChannelsAccount.effective buyer n us ys w
  refine ⟨?_,?_⟩
  · intro p m
    simp [slips,ChoiceLossBook.mem_append] at m
    exact m.elim (g p) (u p)
  simp [slips,plus,i,j,k,t]

end Obligations.Audit.BookClaimMixed
