import Audit.ChoiceInterveningCredit

namespace Obligations.Audit.ChoiceEarmarkedPortion
open Subsidiary (Portion)
open ChoiceBalanceTransfer ChoicePartialPriority ChoicePartialHolders ChoiceInterveningCredit Consistency

/-- Within the assignor's share, track the units previously named in the
second instrument and the units subsequently discharged by the receipt. -/
def survives (retained named paid remaining : Nat) :=
  ∃ q receipt, fits q retained named ∧ fits receipt retained paid ∧ q.hi-q.lo-q.covered [receipt] = remaining

theorem survives_exact (retained named paid remaining : Nat)
    (earmarked : named ≤ retained) (credited : paid ≤ retained) :
    survives retained named paid remaining ↔
      named-paid ≤ remaining ∧ remaining ≤ min named (retained-paid) := by
  constructor
  · rintro ⟨q,r,hq,hr,rfl⟩
    have bounds := (overlap_exact retained named paid _ earmarked credited).mp ⟨q,r,hq,hr,rfl⟩
    rw [hq.2.2]
    unfold lower upper at bounds
    omega
  · intro bounds
    obtain ⟨q,r,hq,hr,common⟩ := (overlap_exact retained named paid (named-remaining) earmarked credited).mpr
      (by unfold lower upper; omega)
    exact ⟨q,r,hq,hr,by rw [hq.2.2,common]; omega⟩

variable [DecidableEq K] [DecidableEq P]
variable (a : Assessment (ChoiceOfferFamily.File P A) Unit) (d e : Deal K P)

def creditOnRetained (face first : Nat) (r : Posting) :=
  if r.forRetained then min (face-min first face) r.cash else 0

def range (face first second common : Nat) (r : Posting) :=
  let named := min second face - common
  let retained := face - min first face
  let used := creditOnRetained face first r
  (named-used,min named (retained-used))

theorem fixed_description (n : Nat) (r : Posting) (p q : Portion)
    (hp : fits p n (min d.amount n)) (hq : fits q n (min e.amount n)) (x : Nat) :
    let named := min e.amount n - p.covered [q]
    let retained := n - min d.amount n
    let used := creditOnRetained n d.amount r
    ((range n d.amount e.amount (p.covered [q]) r).1 ≤ x ∧
      x ≤ (range n d.amount e.amount (p.covered [q]) r).2) ↔ survives retained named used x := by
  have limits := (overlap_exact n _ _ _ (Nat.min_le_right ..) (Nat.min_le_right ..)).mp ⟨p,q,hp,hq,rfl⟩
  unfold lower upper at limits
  apply (survives_exact _ _ _ x (by omega) ?_).symm
  unfold creditOnRetained
  split <;> omega

theorem transfer (ok : consistent a d e) (n : Nat) (pos : 0 < n) (r : Posting)
    (afterFirst : d.effective.before r.time = true) (beforeSecond : r.time.before e.effective = true)
    (p q : Portion) (hp : fits p n (min d.amount n)) (hq : fits q n (min e.amount n)) (x : Nat)
    (possible : survives (n-min d.amount n) (min e.amount n-p.covered [q]) (creditOnRetained n d.amount r) x) :
    let l := ledger d.buyer n d.amount r
    Composition.Witness ClaimTransferConsistency.model (posted a d n r) l ∧
    l.holderLeft+x+(l.retainedLeft-x)+l.discharged = n ∧
    (x = 0 ∨ Composition.Witness ClaimTransferConsistency.model
      (atTransfer a {e with amount := x} l.retainedLeft) ⟨e.buyer,x,l.retainedLeft-x,0,0⟩) := by
  obtain ⟨readyD,readyE,_,_,_,_,ordD,ordE⟩ := ok
  let l := ledger d.buyer n d.amount r
  have bounds := (fixed_description d e n r p q hp hq x).mpr possible
  have cap : x ≤ l.retainedLeft := by
    obtain ⟨_,hi⟩ := bounds
    have remain := Nat.le_trans hi (Nat.min_le_right ..)
    cases h : r.forRetained <;> simpa [l,ledger,creditOnRetained,h] using remain
  obtain ⟨principal,_⟩ := ledger_conserves d.buyer n d.amount r
  change l.holderLeft + l.retainedLeft + l.discharged = n at principal
  refine ⟨posting_witness a d readyD ordD n pos r afterFirst,?_,?_⟩
  · change l.holderLeft+x+(l.retainedLeft-x)+l.discharged = n
    omega
  · by_cases zero : x = 0
    · exact Or.inl zero
    · let effective := {e with amount := x}
      have positive := Nat.pos_of_ne_zero zero
      have valid : ready {a with cut := r.time} effective :=
        ⟨beforeSecond,readyE.2.1,readyE.2.2.1,readyE.2.2.2.1,readyE.2.2.2.2.1,positive⟩
      have old := Nat.lt_of_lt_of_le positive cap
      have eq : opening a.history.original.creditor effective l.retainedLeft =
          some ⟨e.buyer,x,l.retainedLeft-x,0,0⟩ := by
        simp [opening,effective,ordE,Nat.ne_of_gt old,Nat.min_eq_left cap]
      obtain gone | ⟨_,y,hy,w⟩ := (opening_exact {a with cut := r.time} effective valid _ _).mp eq
      · omega
      · cases Option.some.inj hy; exact Or.inr w

/-- Test the originally established overlap and later balance against the
same pre-transfer payment history. Both stages retain a unit-level witness. -/
def check (received : Bool) (other : Nat) (facts : PaymentDirectionConsistency.Facts)
    (n common : Nat) (r : Posting) (x : Nat) :=
  let limits := range n d.amount e.amount common r
  decide (n ∈ supports a d e.amount received other facts common ∧ limits.1 ≤ x ∧ x ≤ limits.2)

theorem check_exact (valid : ChoiceOfferFamily.domain a) (received : Bool) (other : Nat)
    (facts : PaymentDirectionConsistency.Facts) (n common : Nat) (r : Posting) (x : Nat) :
    check a d e received other facts n common r x = true ↔
      ChoiceDirectionBalance.reachable a received other facts n ∧
        ∃ p q, fits p n (min d.amount n) ∧ fits q n (min e.amount n) ∧ p.covered [q] = common ∧
          survives (n-min d.amount n) (min e.amount n-p.covered [q]) (creditOnRetained n d.amount r) x := by
  simp only [check,decide_eq_true_eq,supports_exact a valid]
  constructor
  · rintro ⟨⟨live,p,q,hp,hq,rfl⟩,limits⟩
    exact ⟨live,p,q,hp,hq,rfl,(fixed_description d e n r p q hp hq x).mp limits⟩
  · rintro ⟨live,p,q,hp,hq,rfl,surviving⟩
    exact ⟨⟨live,p,q,hp,hq,rfl⟩,(fixed_description d e n r p q hp hq x).mpr surviving⟩

private def test := check (exampleAssessment 60)
  (⟨1,2,3,50,.ordinary,⟨7,0⟩⟩ : Deal Nat Nat) ⟨1,4,5,40,.ordinary,⟨9,0⟩⟩ true 100
  ⟨.dated 4 4,.unsecured,.unsecured,fun _ => false,.absent⟩

example : range 70 50 40 30 ⟨⟨8,0⟩,15,false⟩ = (10,10) ∧
    range 70 50 40 30 ⟨⟨8,0⟩,15,true⟩ = (0,5) ∧
    test 70 30 ⟨⟨8,0⟩,15,false⟩ 10 = true ∧ test 70 30 ⟨⟨8,0⟩,15,false⟩ 12 = false ∧
    test 70 10 ⟨⟨8,0⟩,15,true⟩ 5 = false := ⟨rfl,rfl,rfl,rfl,rfl⟩

end Obligations.Audit.ChoiceEarmarkedPortion
