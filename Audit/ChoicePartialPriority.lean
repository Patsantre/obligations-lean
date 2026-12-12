import Audit.ChoicePriorityRisk
import Audit.PortionPartitionConsistency

namespace Obligations.Audit.ChoicePartialPriority
open Subsidiary (Portion)
open Consistency ChoiceBalanceTransfer

/-- Two descriptions of portions of the same monetary claim, before any
intervening payment. Numbering the units is an accounting reconstruction. -/
def fits (p : Portion) (face size : Nat) :=
  p.lo ≤ p.hi ∧ p.hi ≤ face ∧ p.hi - p.lo = size

def lower (face first second : Nat) := first + second - face
def upper (first second : Nat) := min first second

theorem overlap_exact (face first second common : Nat) (one : first ≤ face) (two : second ≤ face) :
    (∃ p q, fits p face first ∧ fits q face second ∧ p.covered [q] = common) ↔
      lower face first second ≤ common ∧ common ≤ upper first second := by
  constructor
  · rintro ⟨p,q,⟨hp,ep,rfl⟩,⟨hq,eq,rfl⟩,rfl⟩
    rw [PortionPartitionConsistency.covered_single _ _ hp]
    unfold lower upper
    omega
  · rintro ⟨lo,hi⟩
    unfold lower at lo
    unfold upper at hi
    let p : Portion := ⟨0,first⟩
    let q : Portion := ⟨first-common,first-common+second⟩
    have hp : fits p face first := ⟨Nat.zero_le _,one,Nat.sub_zero _⟩
    have hq : fits q face second := by
      dsimp [q,fits]
      omega
    refine ⟨p,q,hp,hq,?_⟩
    rw [PortionPartitionConsistency.covered_single _ _ hp.1]
    dsimp [p,q]; omega

/-- The same bounds hold when either contract identifies several
noncontiguous groups of units. Each unit is counted in exactly one cell. -/
theorem arbitrary_units (units : List (Bool × Bool)) :
    let first := (units.filter Prod.fst).length
    let second := (units.filter Prod.snd).length
    let common := (units.filter (fun u => u.1 && u.2)).length
    ∃ p q, fits p units.length first ∧ fits q units.length second ∧ p.covered [q] = common := by
  dsimp only
  have counts (xs : List (Bool × Bool)) :
      let a := (xs.filter Prod.fst).length
      let b := (xs.filter Prod.snd).length
      let c := (xs.filter (fun u => u.1 && u.2)).length
      a ≤ xs.length ∧ b ≤ xs.length ∧ c ≤ a ∧ c ≤ b ∧ a+b ≤ xs.length+c := by
    induction xs with
    | nil => exact ⟨by decide,by decide,by decide,by decide,by decide⟩
    | cons x tail ih =>
      obtain ⟨x,y⟩ := x
      cases x <;> cases y <;> simp [List.filter] at ih ⊢ <;> omega
  obtain ⟨capA,capB,ca,cb,bound⟩ := counts units
  apply (overlap_exact _ _ _ _ capA capB).mpr
  unfold upper lower
  omega

/-- Clipping concerns the face covered by each description; the contracts
do not by themselves determine the identity of units in the intersection. -/
def range (face amountOne amountTwo : Nat) :=
  let first := min amountOne face
  let second := min amountTwo face
  (lower face first second,upper first second)

def review (a : Assessment (ChoiceOfferFamily.File P A) Unit) (d : Deal K P) (amountTwo : Nat)
    (received : Bool) (other : Nat) (facts : PaymentDirectionConsistency.Facts) :=
  (ChoiceDirectionBalance.balanceCases (ChoiceOfferCredit.payment a received other) facts).map
    (fun row => row.map fun n => (n,range n d.amount amountTwo))

theorem review_exact (a : Assessment (ChoiceOfferFamily.File P A) Unit) (valid : ChoiceOfferFamily.domain a)
    (d : Deal K P) (amountTwo : Nat) (received : Bool) (other : Nat) (facts : PaymentDirectionConsistency.Facts)
    (n common : Nat) :
    (∃ lo hi, Except.ok (n,lo,hi) ∈ review a d amountTwo received other facts ∧ lo ≤ common ∧ common ≤ hi) ↔
      ChoiceDirectionBalance.reachable a received other facts n ∧
        ∃ p q, fits p n (min d.amount n) ∧ fits q n (min amountTwo n) ∧ p.covered [q] = common := by
  have limits := overlap_exact n (min d.amount n) (min amountTwo n) common (Nat.min_le_right ..) (Nat.min_le_right ..)
  constructor
  · rintro ⟨lo,hi,mem,low,high⟩
    obtain ⟨row,member,h⟩ := List.mem_map.mp mem
    cases row with
    | error err => contradiction
    | ok x =>
      obtain ⟨rfl,eq⟩ := Prod.mk.inj (Except.ok.inj h)
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact ⟨(ChoiceDirectionBalance.cases_reachable a valid received other facts x).mp member,limits.mpr ⟨low,high⟩⟩
  · rintro ⟨live,portions⟩
    exact ⟨_,_,List.mem_map.mpr ⟨.ok n,(ChoiceDirectionBalance.cases_reachable a valid received other facts n).mpr live,rfl⟩,
      limits.mp portions⟩

/-- The accounting witness for the first transfer is the same in every
realization of the overlap. Only the part of the second description lying
outside the first can fit into the assignor's retained balance. -/
theorem first_transfer (a : Assessment (ChoiceOfferFamily.File P A) Unit) (d : Deal K P)
    [DecidableEq K] [DecidableEq P] (ok : ready a d) (ordinary : d.character = .ordinary)
    (n second : Nat) (positive : 0 < n) (p q : Portion)
    (one : fits p n (min d.amount n)) (two : fits q n (min second n)) :
    let first := min d.amount n
    let later := min second n
    let common := p.covered [q]
    let retained := n-first
    let result : ClaimTransferConsistency.Result P := ⟨d.buyer,first,retained,0,0⟩
    Composition.Witness ClaimTransferConsistency.model (atTransfer a d n) result ∧
      later-common ≤ retained ∧ first + (later-common) + (retained-(later-common)) = n := by
  dsimp only
  have opened : opening a.history.original.creditor d n =
      some ⟨d.buyer,min d.amount n,n-min d.amount n,0,0⟩ := by
    simp [opening,Nat.ne_of_gt positive,ordinary]
  obtain empty | ⟨_,x,h,w⟩ := (opening_exact a d ok n _).mp opened
  · omega
  · cases Option.some.inj h
    refine ⟨w,?_⟩
    have limits := (overlap_exact n _ _ _ (Nat.min_le_right d.amount n) (Nat.min_le_right second n)).mp
      ⟨p,q,one,two,rfl⟩
    unfold lower upper at limits
    omega

/-- Restrict successful posting rows by an independently established
overlap. A failed posting remains an explicit error in the original review. -/
def supports (a : Assessment (ChoiceOfferFamily.File P A) Unit) (d : Deal K P) (amountTwo : Nat)
    (received : Bool) (other : Nat) (facts : PaymentDirectionConsistency.Facts) (common : Nat) :=
  (review a d amountTwo received other facts).filterMap fun row => match row with
    | .error _ => none
    | .ok (n,low,high) => if low ≤ common ∧ common ≤ high then some n else none

private theorem member_filterMap (f : α → Option β) (xs : List α) (y : β) :
    y ∈ xs.filterMap f ↔ ∃ x ∈ xs, f x = some y := by
  induction xs with
  | nil => simp [List.filterMap]
  | cons x tail ih =>
    cases h : f x <;> simp [List.filterMap,h,List.mem_cons,ih,or_and_right,exists_or,eq_comm]

theorem supports_exact (a : Assessment (ChoiceOfferFamily.File P A) Unit) (valid : ChoiceOfferFamily.domain a)
    (d : Deal K P) (amountTwo : Nat) (received : Bool) (other : Nat)
    (facts : PaymentDirectionConsistency.Facts) (n common : Nat) :
    n ∈ supports a d amountTwo received other facts common ↔
      ChoiceDirectionBalance.reachable a received other facts n ∧
        ∃ p q, fits p n (min d.amount n) ∧ fits q n (min amountTwo n) ∧ p.covered [q] = common := by
  rw [← review_exact a valid d amountTwo received other facts n common]
  simp only [supports,member_filterMap]
  constructor
  · rintro ⟨prior,mem,eq⟩
    cases prior with
    | error => contradiction
    | ok row =>
      obtain ⟨x,lo,hi⟩ := row
      dsimp only at eq
      split at eq
      · cases eq; exact ⟨lo,hi,mem,by assumption⟩
      · contradiction
  · rintro ⟨lo,hi,mem,limits⟩
    exact ⟨_,mem,by simp [limits]⟩

private def sample := exampleAssessment 60
private def firstDeal : Deal Nat Nat := ⟨1,2,3,50,.ordinary,⟨7,0⟩⟩
private def equalDue : PaymentDirectionConsistency.Facts := ⟨.dated 4 4,.unsecured,.unsecured,fun _ => false,.absent⟩

example : supports sample firstDeal 40 true 100 equalDue 10 = [100] ∧
    supports sample firstDeal 40 true 100 equalDue 30 = [100,70] ∧
    supports sample firstDeal 40 true 100 equalDue 41 = [] := ⟨rfl,rfl,rfl⟩

example : review sample firstDeal 40 true 100 equalDue =
      [.ok (40,40,40),.ok (100,0,40),.ok (70,20,40)] := rfl

end Obligations.Audit.ChoicePartialPriority
