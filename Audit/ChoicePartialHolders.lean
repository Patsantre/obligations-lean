import Audit.ChoicePartialPriority

namespace Obligations.Audit.ChoicePartialHolders
open Subsidiary (Portion)
open ChoiceBalanceTransfer ChoicePartialPriority Consistency

structure Balances where
  first : Nat
  second : Nat
  retained : Nat
  deriving DecidableEq

def distribute (face first second common : Nat) : Balances :=
  let one := min first face
  let two := min second face - common
  ⟨one,two,face-one-two⟩

/-- Only the part independently established to have remained with the
assignor is entered as the object of the second effective disposition. -/
def consistent (a : Assessment (ChoiceOfferFamily.File P A) Unit) (d e : Deal K P) :=
  ready a d ∧ ready a e ∧ d.claimId = e.claimId ∧ d.dealId ≠ e.dealId ∧
  d.buyer ≠ e.buyer ∧ d.effective.before e.effective = true ∧
  d.character = .ordinary ∧ e.character = .ordinary

variable [DecidableEq K] [DecidableEq P]
variable (a : Assessment (ChoiceOfferFamily.File P A) Unit) (d e : Deal K P)

theorem two_transfers (ok : consistent a d e) (n : Nat) (positive : 0 < n) (p q : Portion)
    (one : fits p n (min d.amount n)) (two : fits q n (min e.amount n)) :
    let b := distribute n d.amount e.amount (p.covered [q])
    let old := n - b.first
    let effective := {e with amount := b.second}
    Composition.Witness ClaimTransferConsistency.model (atTransfer a d n)
      ⟨d.buyer,b.first,old,0,0⟩ ∧
    b.first + b.second + b.retained = n ∧
    ((b.second = 0 ∧ b.retained = old) ∨
     (0 < b.second ∧ Composition.Witness ClaimTransferConsistency.model (atTransfer a effective old)
       ⟨e.buyer,b.second,b.retained,0,0⟩)) := by
  obtain ⟨readyD,readyE,_,_,_,_,ordD,ordE⟩ := ok
  obtain ⟨w,cap,total⟩ := first_transfer a d readyD ordD n e.amount positive p q one two
  refine ⟨w,total,?_⟩
  let amount := min e.amount n - p.covered [q]
  change amount ≤ n - min d.amount n at cap
  by_cases zero : amount = 0
  · exact Or.inl ⟨zero,by change _ - amount = _; rw [zero,Nat.sub_zero]; rfl⟩
  · have pos : 0 < amount := Nat.pos_of_ne_zero zero
    have oldPos : 0 < n - min d.amount n := Nat.lt_of_lt_of_le pos cap
    let effective := {e with amount := amount}
    have readyPart : ready a effective :=
      ⟨readyE.1,readyE.2.1,readyE.2.2.1,readyE.2.2.2.1,readyE.2.2.2.2.1,pos⟩
    have opened : opening a.history.original.creditor effective (n - min d.amount n) =
        some ⟨e.buyer,amount,n - min d.amount n - amount,0,0⟩ := by
      simp [opening,effective,ordE,Nat.ne_of_gt oldPos,Nat.min_eq_left cap]
    obtain empty | ⟨_,x,h,w2⟩ := (opening_exact a effective readyPart _ _).mp opened
    · omega
    · cases Option.some.inj h
      exact Or.inr ⟨pos,w2⟩

/-- A three-account statement reconstructs both the face and the common
part. Its numerical compatibility can therefore be tested without guessing
either from a single creditor's balance. -/
theorem statement_exact (valid : ChoiceOfferFamily.domain a) (received : Bool) (other : Nat)
    (facts : PaymentDirectionConsistency.Facts) (b : Balances) :
    (∃ n, ChoiceDirectionBalance.reachable a received other facts n ∧
      ∃ p q, fits p n (min d.amount n) ∧ fits q n (min e.amount n) ∧
        distribute n d.amount e.amount (p.covered [q]) = b) ↔
      let n := b.first + b.second + b.retained
      let common := min e.amount n - b.second
      n ∈ supports a d e.amount received other facts common ∧
        distribute n d.amount e.amount common = b := by
  constructor
  · rintro ⟨n,live,p,q,hp,hq,rfl⟩
    let common := p.covered [q]
    have bounds := (overlap_exact n _ _ common (Nat.min_le_right d.amount n) (Nat.min_le_right e.amount n)).mp
      ⟨p,q,hp,hq,rfl⟩
    unfold lower upper at bounds
    let x := min d.amount n
    let y := min e.amount n
    have fit : y-common ≤ n-x := by dsimp [x,y]; omega
    have sum : x + (y-common) + (n-x-(y-common)) = n := by
      have cap : x ≤ n := Nat.min_le_right ..; omega
    have inverse : y - (y-common) = common := by dsimp [y]; omega
    change _ ∈ supports _ _ _ _ _ _ _ ∧ _
    dsimp only [distribute]
    change x + (y-common) + (n-x-(y-common)) ∈ _ ∧ _
    simp only [show x + (y-common) + (n-x-(y-common)) = n from sum]
    change n ∈ supports a d e.amount received other facts (y-(y-common)) ∧ _
    rw [inverse]
    exact ⟨(supports_exact a valid d e.amount received other facts n common).mpr ⟨live,p,q,hp,hq,rfl⟩,rfl⟩
  · rintro ⟨supported,same⟩
    obtain ⟨live,p,q,hp,hq,eq⟩ := (supports_exact a valid d e.amount received other facts _ _).mp supported
    exact ⟨_,live,p,q,hp,hq,eq ▸ same⟩

def check (received : Bool) (other : Nat) (facts : PaymentDirectionConsistency.Facts) (b : Balances) :=
  let n := b.first + b.second + b.retained
  let common := min e.amount n - b.second
  decide (n ∈ supports a d e.amount received other facts common ∧ distribute n d.amount e.amount common = b)

theorem check_exact (valid : ChoiceOfferFamily.domain a) (received : Bool) (other : Nat)
    (facts : PaymentDirectionConsistency.Facts) (b : Balances) :
    check a d e received other facts b = true ↔
      ∃ n, ChoiceDirectionBalance.reachable a received other facts n ∧
        ∃ p q, fits p n (min d.amount n) ∧ fits q n (min e.amount n) ∧
          distribute n d.amount e.amount (p.covered [q]) = b := by
  simp only [check,decide_eq_true_eq]
  exact (statement_exact a d e valid received other facts b).symm

def Balances.swapped (b : Balances) : Balances := ⟨b.second,b.first,b.retained⟩

private theorem statement_face (n x y : Nat) (p q : Portion)
    (hp : fits p n (min x n)) (hq : fits q n (min y n)) :
    let b := distribute n x y (p.covered [q])
    b.first + b.second + b.retained = n := by
  have limits := (overlap_exact n _ _ _ (Nat.min_le_right x n) (Nat.min_le_right y n)).mp
    ⟨p,q,hp,hq,rfl⟩
  unfold lower upper at limits
  dsimp [distribute]
  omega

/-- Compatibility in the reverse priority hypothesis, with the identities
of the two observed holders preserved. The dates themselves require evidence. -/
theorem reverse_iff (valid : ChoiceOfferFamily.domain a) (received : Bool) (other : Nat)
    (facts : PaymentDirectionConsistency.Facts) (b : Balances)
    (forward : check a d e received other facts b = true) :
    check a e d received other facts b.swapped = true ↔
      b.second = min e.amount (b.first + b.second + b.retained) := by
  constructor
  · intro reverseOrder
    obtain ⟨n,_,p,q,hp,hq,eq⟩ := (check_exact a e d valid received other facts b.swapped).mp reverseOrder
    have total := statement_face n e.amount d.amount p q hp hq
    dsimp only at total
    rw [eq] at total
    have second := congrArg Balances.first eq
    change min e.amount n = b.second at second
    change b.second + b.first + b.retained = n at total
    rw [Nat.add_comm b.first b.second,total]
    exact second.symm
  · intro full
    obtain ⟨n,live,p,q,hp,hq,eq⟩ := (check_exact a d e valid received other facts b).mp forward
    have total := statement_face n d.amount e.amount p q hp hq
    dsimp only at total
    rw [eq] at total
    rw [total] at full
    have second := congrArg Balances.second eq
    change min e.amount n - p.covered [q] = b.second at second
    have limits := (overlap_exact n _ _ _ (Nat.min_le_right d.amount n) (Nat.min_le_right e.amount n)).mp
      ⟨p,q,hp,hq,rfl⟩
    unfold lower upper at limits
    have disjoint : p.covered [q] = 0 := by omega
    have reverseDisjoint : q.covered [p] = 0 := by
      rw [PortionPartitionConsistency.covered_single _ _ hq.1,Nat.min_comm,Nat.max_comm,
        ← PortionPartitionConsistency.covered_single _ _ hp.1]
      exact disjoint
    apply (check_exact a e d valid received other facts b.swapped).mpr
    refine ⟨n,live,q,p,hq,hp,?_⟩
    rw [← eq,disjoint,reverseDisjoint]
    simp [Balances.swapped,distribute,Nat.sub_sub,Nat.add_comm]

/-- At fixed portions the two candidate chronologies agree on all three
named accounts exactly when the two descriptions have zero intersection. -/
theorem orders_coincide (n x y : Nat) (p q : Portion)
    (hp : fits p n (min x n)) (hq : fits q n (min y n)) :
    distribute n x y (p.covered [q]) =
      (distribute n y x (q.covered [p])).swapped ↔ p.covered [q] = 0 := by
  have both : q.covered [p] = p.covered [q] := by
    rw [PortionPartitionConsistency.covered_single _ _ hp.1,
      PortionPartitionConsistency.covered_single _ _ hq.1,Nat.min_comm,Nat.max_comm]
  rw [both]
  constructor
  · intro eq
    have low := congrArg Balances.second eq
    change min y n - p.covered [q] = min y n at low
    have limits := (overlap_exact n _ _ _ (Nat.min_le_right x n) (Nat.min_le_right y n)).mp ⟨p,q,hp,hq,rfl⟩
    unfold upper at limits
    omega
  · intro zero
    simp [zero,distribute,Balances.swapped,Nat.sub_sub,Nat.add_comm]

inductive PriorityVersion where | firstEarlier | secondEarlier
  deriving DecidableEq

def orders (received : Bool) (other : Nat) (facts : PaymentDirectionConsistency.Facts) (b : Balances) :=
  [PriorityVersion.firstEarlier,.secondEarlier].filter fun version => match version with
    | .firstEarlier => check a d e received other facts b
    | .secondEarlier => check a e d received other facts b.swapped

theorem ambiguous_exact (valid : ChoiceOfferFamily.domain a) (received : Bool) (other : Nat)
    (facts : PaymentDirectionConsistency.Facts) (b : Balances) :
    orders a d e received other facts b = [.firstEarlier,.secondEarlier] ↔
      ∃ n, ChoiceDirectionBalance.reachable a received other facts n ∧
        ∃ p q, fits p n (min d.amount n) ∧ fits q n (min e.amount n) ∧
          p.covered [q] = 0 ∧ distribute n d.amount e.amount 0 = b := by
  let fwd := check a d e received other facts b
  let rev := check a e d received other facts b.swapped
  have two : orders a d e received other facts b = [.firstEarlier,.secondEarlier] ↔ fwd = true ∧ rev = true := by
    change ([PriorityVersion.firstEarlier,.secondEarlier].filter (fun v =>
      match v with | .firstEarlier => fwd | .secondEarlier => rev) = _) ↔ _
    cases fwd <;> cases rev <;> decide
  rw [two]
  constructor
  · rintro ⟨yes,back⟩
    have full := (reverse_iff a d e valid received other facts b yes).mp back
    obtain ⟨n,live,p,q,hp,hq,eq⟩ := (check_exact a d e valid received other facts b).mp yes
    have total := statement_face n d.amount e.amount p q hp hq
    dsimp only at total
    rw [eq] at total
    rw [total] at full
    have observed := congrArg Balances.second eq
    change min e.amount n - p.covered [q] = b.second at observed
    have bounds := (overlap_exact n _ _ _ (Nat.min_le_right d.amount n) (Nat.min_le_right e.amount n)).mp
      ⟨p,q,hp,hq,rfl⟩
    unfold upper at bounds
    have zero : p.covered [q] = 0 := by omega
    exact ⟨n,live,p,q,hp,hq,zero,zero ▸ eq⟩
  · rintro ⟨n,live,p,q,hp,hq,zero,eq⟩
    rw [← zero] at eq
    have forward := (check_exact a d e valid received other facts b).mpr ⟨n,live,p,q,hp,hq,eq⟩
    refine ⟨forward,(reverse_iff a d e valid received other facts b forward).mpr ?_⟩
    have total := statement_face n d.amount e.amount p q hp hq
    dsimp only at total
    rw [eq] at total
    rw [total,← eq,zero]
    simp [distribute]

private def test (b : Balances) :=
  check (exampleAssessment 60)
    (⟨1,2,3,50,.ordinary,⟨7,0⟩⟩ : Deal Nat Nat) ⟨1,4,5,40,.ordinary,⟨8,0⟩⟩ true 100
    ⟨.dated 4 4,.unsecured,.unsecured,fun _ => false,.absent⟩ b

example : test ⟨50,10,10⟩ = true ∧ test ⟨50,0,20⟩ = true ∧ test ⟨40,0,0⟩ = true ∧
    test ⟨45,15,10⟩ = false ∧ test ⟨50,21,0⟩ = false := ⟨rfl,rfl,rfl,rfl,rfl⟩

private def reviewOrders := orders (exampleAssessment 60)
  (⟨1,2,3,50,.ordinary,⟨7,0⟩⟩ : Deal Nat Nat) ⟨1,4,5,40,.ordinary,⟨8,0⟩⟩ true 100
  ⟨.dated 4 4,.unsecured,.unsecured,fun _ => false,.absent⟩

example : reviewOrders ⟨50,10,10⟩ = [.firstEarlier] ∧ reviewOrders ⟨20,40,10⟩ = [.secondEarlier] ∧
    reviewOrders ⟨50,40,10⟩ = [.firstEarlier,.secondEarlier] ∧ reviewOrders ⟨45,15,10⟩ = [] :=
  ⟨rfl,rfl,rfl,rfl⟩

end Obligations.Audit.ChoicePartialHolders
