import Audit.BookClaimMixedUnits
namespace Obligations.Audit.BookClaimMonotone
open PaymentAllocation BookClaimDivision
open PaymentDischargeConsistency (room)
set_option maxHeartbeats 4000000

theorem ratio (a b c d x u y v p : Nat) (ac : a ≤ c) (bd : b ≤ d)
    (xa : x ≤ a) (ub : u ≤ b) (e : x+u = min p (a+b)) (f : y+v = min p (c+d))
    (g : x*b = u*a) (h : y*d = v*c) : a-x ≤ c-y := by
  by_cases small : p < a+b
  · have p1 : x+u = p := by omega
    have p2 : y+v = p := by omega
    have one : x*(a+b) = p*a := by rw [Nat.mul_add,g,←Nat.add_mul,p1]
    have two : y*(c+d) = p*c := by rw [Nat.mul_add,h,←Nat.add_mul,p2]
    have comp : y*a ≤ x*c := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < a+b by omega)
      calc
        (a+b)*(y*a) ≤ (c+d)*(y*a) := Nat.mul_le_mul_right _ (by omega)
        _ = (y*(c+d))*a := by simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
        _ = (x*(a+b))*c := by rw [two,one];simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
        _ = (a+b)*(x*c) := by simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
    by_cases lt : a-x ≤ c-y
    · exact lt
    have s : a*(c-y) < c*(a-x) := Nat.lt_of_le_of_lt
      (Nat.mul_le_mul_right _ ac) (Nat.mul_lt_mul_of_pos_left (by omega) (by omega))
    rw [Nat.mul_sub_left_distrib,Nat.mul_sub_left_distrib,Nat.mul_comm c a,
      Nat.mul_comm a y,Nat.mul_comm c x] at s
    omega
  omega

def below (b c : Amounts) := b.first ≤ c.first ∧ b.second ≤ c.second

theorem step (b c : Amounts) (r : Row) (x y : Line)
    (le : below b c) (h : lawful b r x) (g : lawful c r y) :
    below (after b x) (after c y) := by
  obtain ⟨o,a,⟨u,v,p,t⟩,_⟩ := h
  obtain ⟨k,d,⟨w,z,q,s⟩,_⟩ := g
  rw [a] at d
  cases d
  obtain ⟨i,j⟩ := le
  simp only [below,after]
  cases o with
  | only side => cases side <;> simp [Amounts.total,room] at p q s t <;> constructor <;> omega
  | firstThen side => cases side <;> simp [Amounts.total,room] at p q s t <;> constructor <;> omega
  | proportional =>
    simp only [Amounts.total,room] at p q s t
    refine ⟨ratio _ _ _ _ _ _ _ _ _ i j u v p q t s,?_⟩
    rw [Nat.add_comm,Nat.add_comm b.first] at p
    rw [Nat.add_comm,Nat.add_comm c.first] at q
    exact ratio _ _ _ _ _ _ _ _ _ j i v u p q t.symm s.symm

open BookClaimChannels
open BookClaimCession (original)
open BookClaimScale (magnify)

def offer (r : Row) : Nat :=
  if original r.money then 0 else
  match BookImpute.choose r.facts with
  | .ok (.only .second) => 0
  | _ => r.money.amount

def capacity : List Row → Nat
  | [] => 0
  | r::rs => offer r + capacity rs

theorem scaleCapacity (k : Nat) (rs : List Row) :
    capacity (rs.map (magnify k)) = k * capacity rs := by
  induction rs with
  | nil => simp [capacity]
  | cons r rs ih =>
    have eq : offer (magnify k r) = k * offer r := by
      have same : original (magnify k r).money = original r.money := rfl
      simp only [offer,same]
      rw [show (magnify k r).facts = r.facts from rfl]
      split <;> first | simp | split <;> simp [magnify]
    rw [List.map,capacity,eq,ih,capacity,Nat.mul_add]

theorem atBuyer (s : State) (r : Row) (x : Line) (h : lawful (s.atRow r) r x) :
    (s.next r x).acquired = s.acquired - offer r := by
  cases e : original r.money with
  | true => simp [offer,State.next,e]
  | false =>
    obtain ⟨o,a,⟨u,v,p,_⟩,_⟩ := h
    simp only [State.next,State.atRow,e,Bool.false_eq_true,if_false,offer,a] at *
    cases o with
    | only side => cases side <;> simp [room,Amounts.total] at p ⊢ <;> omega
    | firstThen side => cases side <;> simp [room,Amounts.total] at p ⊢ <;> omega
    | proportional => simp [room,Amounts.total] at p ⊢;omega

theorem buyer (s : State) (rs : List Row) (xs : List Line) (h : legal s rs xs) :
    (finish s rs xs).acquired = s.acquired - capacity rs := by
  induction rs generalizing s xs with
  | nil => cases xs <;> first | rfl | contradiction
  | cons r rs ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      rw [finish,ih _ _ h.2,atBuyer _ _ _ h.1,capacity]
      omega

theorem seller (s t : State) (rs : List Row) (xs ys : List Line)
    (le : below s.held t.held) (h : legal s rs xs) (g : legal t rs ys) :
    below (finish s rs xs).held (finish t rs ys).held := by
  induction rs generalizing s t xs ys with
  | nil => cases xs <;> cases ys <;> first | exact le | contradiction
  | cons r rs ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      cases ys with
      | nil => contradiction
      | cons y ys =>
        apply ih _ _ _ _ _ h.2 g.2
        have p := h.1
        have q := g.1
        cases e : original r.money <;> simp [State.atRow,State.next,e] at p q ⊢
        · exact le
        exact step _ _ _ _ _ le p q

end Obligations.Audit.BookClaimMonotone
