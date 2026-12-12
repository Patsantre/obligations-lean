import Audit.ChoiceDatedHolders

namespace Obligations.Audit.ChoiceInterveningCredit
open ChoiceBalanceTransfer ChoicePartialHolders ChoicePartialPriority Consistency
open Subsidiary (Portion)

structure Posting where
  time : Surety.Moment
  cash : Nat
  forRetained : Bool

def posted (a : Assessment (ChoiceOfferFamily.File P A) Unit) (d : Deal K P) (n : Nat) (r : Posting) :=
  let v := atTransfer a d n
  {v with cut := r.time,history := {v.history with payments := [(r.forRetained,r.cash)]}}

def ledger (buyer : P) (n amount : Nat) (r : Posting) : ClaimTransferConsistency.Result P :=
  let first := min amount n
  let retained := n-first
  let used := min (if r.forRetained then retained else first) r.cash
  ⟨buyer,if r.forRetained then first else first-used,
    if r.forRetained then retained-used else retained,r.cash-used,used⟩

variable [DecidableEq K] [DecidableEq P]
variable (a : Assessment (ChoiceOfferFamily.File P A) Unit) (d e : Deal K P)

theorem posting_witness (ok : ready a d) (ordinary : d.character = .ordinary) (n : Nat) (pos : 0 < n)
    (r : Posting) (afterFirst : d.effective.before r.time = true) :
    Composition.Witness ClaimTransferConsistency.model (posted a d n r) (ledger d.buyer n d.amount r) := by
  have clock : r.time.before d.effective = false := by
    simp [Surety.Moment.before] at afterFirst ⊢
    omega
  have adm : ClaimTransferConsistency.model.admissible (posted a d n r) :=
    ⟨⟨rfl,ok.2.2.1,ok.2.2.2.1,ok.2.2.2.2.1,pos,ok.2.2.2.2.2⟩,clock⟩
  obtain ⟨o,w⟩ := ClaimTransferConsistency.transfer_realizable _ adm
  have eq := w.1
  obtain ⟨id,deal,buyer,amount,char,eff⟩ := d
  cases ordinary
  obtain ⟨t,cash,side⟩ := r
  let first := min amount n
  let old := n-first
  have same : o = ledger buyer n amount ⟨t,cash,side⟩ := by
    cases side with
    | false =>
      change o = ⟨buyer,first-cash,old-0,(cash-first)+(0-old),min cash first + min 0 old⟩ at eq
      rw [eq]
      change _ = ⟨buyer,first-min first cash,old,cash-min first cash,min first cash⟩
      congr 1 <;> omega
    | true =>
      change o = ⟨buyer,first-0,old-cash,(0-first)+(cash-old),min 0 first + min cash old⟩ at eq
      rw [eq]
      change _ = ⟨buyer,first,old-min old cash,cash-min old cash,min old cash⟩
      congr 1 <;> omega
  exact same ▸ w

theorem ledger_conserves (buyer : P) (n amount : Nat) (r : Posting) :
    let l := ledger buyer n amount r
    l.holderLeft + l.retainedLeft + l.discharged = n ∧ l.excess + l.discharged = r.cash := by
  obtain ⟨t,cash,b⟩ := r
  cases b <;> simp [ledger] <;> omega

/-- Portions for the second disposition are identified on the surviving
claim after this receipt. The first purchaser keeps its unpaid balance. -/
theorem joint (ok : consistent a d e) (n : Nat) (pos : 0 < n) (r : Posting)
    (afterFirst : d.effective.before r.time = true) (beforeSecond : r.time.before e.effective = true)
    (p q : Portion)
    (firstPart : let l := ledger d.buyer n d.amount r
      fits p (l.holderLeft+l.retainedLeft) l.holderLeft)
    (secondPart : let l := ledger d.buyer n d.amount r
      fits q (l.holderLeft+l.retainedLeft) (min e.amount (l.holderLeft+l.retainedLeft))) :
    let l := ledger d.buyer n d.amount r
    let fresh := min e.amount (l.holderLeft+l.retainedLeft) - p.covered [q]
    let retained := l.retainedLeft-fresh
    Composition.Witness ClaimTransferConsistency.model (posted a d n r) l ∧
      l.holderLeft + fresh + retained + l.discharged = n ∧ l.excess + l.discharged = r.cash ∧
      ((fresh = 0 ∧ retained = l.retainedLeft) ∨ (0 < fresh ∧
        Composition.Witness ClaimTransferConsistency.model (atTransfer a {e with amount := fresh} l.retainedLeft)
          ⟨e.buyer,fresh,retained,0,0⟩)) := by
  obtain ⟨readyD,readyE,_,_,_,_,ordD,ordE⟩ := ok
  let l := ledger d.buyer n d.amount r
  let sum := l.holderLeft+l.retainedLeft
  let fresh := min e.amount sum - p.covered [q]
  have limits := (overlap_exact sum l.holderLeft (min e.amount sum) _ (Nat.le_add_right ..)
    (Nat.min_le_right ..)).mp ⟨p,q,firstPart,secondPart,rfl⟩
  have bound : fresh ≤ l.retainedLeft := by
    unfold lower upper at limits
    dsimp only [fresh,sum] at *
    omega
  obtain ⟨principal,receipt⟩ := ledger_conserves d.buyer n d.amount r
  change l.holderLeft + l.retainedLeft + l.discharged = n at principal
  refine ⟨posting_witness a d readyD ordD n pos r afterFirst,?_,receipt,?_⟩
  · change l.holderLeft + fresh + (l.retainedLeft-fresh) + l.discharged = n
    omega
  · by_cases zero : fresh = 0
    · exact Or.inl ⟨zero,by change l.retainedLeft-fresh = l.retainedLeft; simp [zero]⟩
    · have positive := Nat.pos_of_ne_zero zero
      have remains := Nat.lt_of_lt_of_le positive bound
      let effective := {e with amount := fresh}
      have valid : ready {a with cut := r.time} effective :=
        ⟨beforeSecond,readyE.2.1,readyE.2.2.1,readyE.2.2.2.1,readyE.2.2.2.2.1,positive⟩
      have openEq : opening a.history.original.creditor effective l.retainedLeft =
          some ⟨e.buyer,fresh,l.retainedLeft-fresh,0,0⟩ := by
        simp [opening,effective,ordE,Nat.ne_of_gt remains,Nat.min_eq_left bound]
      obtain gone | ⟨_,x,h,w⟩ := (opening_exact {a with cut := r.time} effective valid _ _).mp openEq
      · omega
      · cases Option.some.inj h
        exact Or.inr ⟨positive,w⟩

/-- The second buyer's possible balance, for every originally supported
principal and with no other intervening event. -/
def rangeAfter (n : Nat) (r : Posting) :=
  let l := ledger d.buyer n d.amount r
  let size := min e.amount (l.holderLeft+l.retainedLeft)
  (size - min size l.holderLeft, min size l.retainedLeft)

theorem range_exact (n credit : Nat) (r : Posting) :
    let l := ledger d.buyer n d.amount r
    let size := min e.amount (l.holderLeft+l.retainedLeft)
    ((rangeAfter d e n r).1 ≤ credit ∧ credit ≤ (rangeAfter d e n r).2) ↔
      ∃ p q, fits p (l.holderLeft+l.retainedLeft) l.holderLeft ∧
        fits q (l.holderLeft+l.retainedLeft) size ∧ size - p.covered [q] = credit := by
  let l := ledger d.buyer n d.amount r
  let size := min e.amount (l.holderLeft+l.retainedLeft)
  have lim := overlap_exact (l.holderLeft+l.retainedLeft) l.holderLeft size
  have cap : size ≤ l.holderLeft+l.retainedLeft := Nat.min_le_right .. 
  change (size - min size l.holderLeft ≤ credit ∧ credit ≤ min size l.retainedLeft) ↔ _
  constructor
  · intro bounds
    obtain ⟨p,q,hp,hq,h⟩ := (lim (size-credit) (Nat.le_add_right ..) cap).mpr
      (by unfold lower upper; omega)
    exact ⟨p,q,hp,hq,by change size - p.covered [q] = credit; rw [h]; omega⟩
  · rintro ⟨p,q,hp,hq,rfl⟩
    have bounds := (lim (p.covered [q]) (Nat.le_add_right ..) cap).mp ⟨p,q,hp,hq,rfl⟩
    unfold lower upper at bounds
    change size - min size l.holderLeft ≤ size - p.covered [q] ∧ size - p.covered [q] ≤ min size l.retainedLeft
    omega

private def limits := rangeAfter (⟨1,2,3,50,.ordinary,⟨7,0⟩⟩ : Deal Nat Nat)
  ⟨1,4,5,40,.ordinary,⟨9,0⟩⟩ 70
example : limits ⟨⟨8,0⟩,15,true⟩ = (0,5) ∧ limits ⟨⟨8,0⟩,15,false⟩ = (5,20) ∧
    limits ⟨⟨8,0⟩,30,true⟩ = (0,0) := ⟨rfl,rfl,rfl⟩

end Obligations.Audit.ChoiceInterveningCredit
