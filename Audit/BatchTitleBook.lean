import Audit.BatchTitle

namespace Obligations.Audit.BatchTitleBook
open Consistency Composition BatchTimeline BatchPayments BatchSettlement BatchMixedPayments
open BatchHandovers BatchIdentityFields
open ClaimTransferConsistency (credited sumFor)
open WireConsistency (Reading)
open Surety (Moment)

variable {I P Q R : Type} [DecidableEq P]

/-- После расчёта с продавцом отдельно учитываем поступления новому
кредитору в счёт части требования, указанной в квитанции. -/
structure Row where
  receipt : String
  posted : Nat
  acquired : Nat
  later : Nat

def Row.remaining (z : Row) := z.acquired - z.later
def Row.excess (z : Row) := z.later - z.acquired
def Row.repaid (z : Row) := min z.later z.acquired
def Row.extinguished (z : Row) := z.posted - z.acquired + z.repaid

def direct (xs : List Nat) := xs.map (fun x => (false,x))
theorem direct_sum (xs : List Nat) :
    sumFor false (direct xs) = sum id xs ∧ sumFor true (direct xs) = 0 := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons h t ih =>
    change sumFor false ((false,h)::direct t) = _ ∧ sumFor true ((false,h)::direct t) = _
    simp [sumFor,sum,ih.1,ih.2]

variable (follow : String → List Nat)
def row (k : String) (r : Answer) : Line P Q R → Row
  | .wire _ _ => ⟨k,r.1.total,0,0⟩
  | .cash c => ⟨k,r.1.total,ThirdPartyConsistency.acquired c.history.basis
      (balances c).first (r.2 (.debt .first)),sum id (follow k)⟩

def recorded (c : Cash P Q R) (z : Row) :=
  let v := c.history.toFile
  0 < z.acquired →
    ∃ a, (ThirdPartyTitle.ledger v).atTime (ThirdPartyReceipt.effective v) = .ok a ∧
      a.finding = .passed ∧
      let after := credited a (direct (follow z.receipt))
      after.holder = c.history.payment.payer ∧ after.holderBalance = z.remaining ∧
      after.discharged = z.repaid ∧ after.otherUnapplied = z.excess ∧
      after.retained + z.remaining + z.extinguished = (balances c).first

variable (ns : Notices P) (b : Ledger P) (k : String) (r : Answer)

theorem record_cash (c : Cash P Q R) (o : ThirdPartyClaims.Outcome P Unit)
    (w : report c ns b r o) (split : BatchTitle.closed c r o) (zero : r.1.second = 0) :
    recorded follow c (row follow k r (.cash c)) := by
  obtain ⟨_,total,_,account⟩ := split
  have acq := w.2.2.2.2.1
  simp only [recorded,row,Row.remaining,Row.repaid,Row.excess,Row.extinguished,
    PaymentAllocation.Amounts.total,zero,Nat.add_zero,← acq]
  intro pos
  obtain ⟨a,run,passed,_,_,_,history⟩ := account pos
  obtain ⟨holder,left,right,dis,over,_⟩ := history (direct (follow k))
  obtain ⟨x,y⟩ := direct_sum (follow k)
  rw [x] at left
  rw [y,Nat.sub_zero] at right
  rw [x,y,Nat.zero_min,Nat.add_zero] at dis
  rw [x,y,Nat.add_zero,dis] at over
  refine ⟨a,run,passed,holder,left,dis,by omega,?_⟩
  rw [right]
  omega

variable (plan : String → Line P Q R)
def book (ks : List String) (rs : List Answer) :=
  (ks.zip rs).map (fun p => row follow p.1 p.2 (plan p.1))

def evidence (before : Ledger P) (key : String) (ans : Answer) : Line P Q R → Prop
  | .wire _ _ => True
  | .cash c => ∃ out, report c ns before ans out ∧ BatchTitle.closed c ans out ∧
      recorded follow c (row follow key ans (.cash c))

variable (src : BatchTiming.Source P) (cut : Moment) (reading : Reading)
theorem together (ks : List String) (rs : List Answer)
    (ok : path ns b (events plan ks) rs)
    (validity : checked src cut reading ns plan b ks rs)
    (facts : reports src cut reading ns plan b ks rs) :
    rows (evidence follow ns) plan b ks rs ∧
    (∀ z ∈ book follow plan ks rs, z.acquired ≤ z.posted) ∧
    sum Row.posted (book follow plan ks rs) + sum (fun z => z.2 .unapplied) rs =
      sum (fun e => e.payment.cash) (events plan ks) := by
  induction ks generalizing b rs with
  | nil =>
    cases rs with
    | nil => exact ⟨trivial,by simp [book],rfl⟩
    | cons => contradiction
  | cons key ks ih =>
    cases rs with
    | nil => contradiction
    | cons ans rs =>
      change accepted ns b (toEvent (plan key)) ans ∧
        path ns (write b (toEvent (plan key)) ans) (events plan ks) rs at ok
      obtain ⟨tail,cap,bal⟩ := ih _ _ ok.2 validity.2 facts.2
      have head : evidence follow ns b key ans (plan key) ∧
          (row follow key ans (plan key)).acquired ≤ (row follow key ans (plan key)).posted ∧
          (row follow key ans (plan key)).posted + ans.2 .unapplied = (toEvent (plan key)).payment.cash := by
        have h := ok.1
        have v := validity.1
        have f := facts.1
        obtain ⟨_,_,_,⟨_,_,_,_,_,_,pair⟩,_⟩ := ok.1
        have money : ans.2 .unapplied + ans.1.total = (toEvent (plan key)).payment.cash := pair.1.2.2.2
        rw [Nat.add_comm] at money
        cases e : plan key with
        | wire t d => rw [e] at money; exact ⟨trivial,Nat.zero_le _,money⟩
        | cash c =>
          rw [e] at h v f money
          obtain ⟨o,w⟩ := f.1
          have split := BatchTitle.close c ns b ans o v.2.1 v.2.2.1 h w
          have zero : ans.1.second = 0 := (receipt c ns b ans v.2.2.1 h).1.1.2.2.2
          refine ⟨⟨o,w,split,record_cash follow ns b key ans c o w split zero⟩,?_,money⟩
          simp only [row,← w.2.2.2.2.1,PaymentAllocation.Amounts.total,zero,Nat.add_zero]
          exact split.2.2.1
      refine ⟨⟨head.1,tail⟩,?_,?_⟩
      · intro z hz
        rcases List.mem_cons.mp hz with he|ht
        · subst z; exact head.2.1
        · exact cap z ht
      change (_ + sum Row.posted (book follow plan ks rs)) + (_ + _) =
        (toEvent (plan key)).payment.cash + sum (fun e => e.payment.cash) (events plan ks)
      rw [← head.2.2,← bal]
      exact Nat.add_add_add_comm _ _ _ _

theorem totals (zs : List Row) (cap : ∀ z ∈ zs, z.acquired ≤ z.posted) :
    sum Row.extinguished zs + sum Row.remaining zs = sum Row.posted zs ∧
    sum Row.repaid zs + sum Row.excess zs = sum Row.later zs ∧
    sum Row.repaid zs + sum Row.remaining zs = sum Row.acquired zs := by
  induction zs with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons z zs ih =>
    obtain ⟨a,b,c⟩ := ih (fun y h => cap y (List.mem_cons_of_mem _ h))
    have bound := cap z (List.mem_cons_self ..)
    simp only [sum,Row.extinguished,Row.repaid,Row.excess,Row.remaining]
    exact ⟨by omega,by omega,by omega⟩

variable (s : Archive P) (req : I → Request P) (docs : List String)
  (a : Assessment (BatchParagraphs.Input P) Unit) (rs : List Answer) (x : Base I P)

def reconciled :=
  let ids := BatchWires.unique docs
  let zs := book follow plan ids rs
  rows (evidence follow a.history.2) plan a.history.1 ids rs ∧
  (∀ z ∈ zs, z.acquired ≤ z.posted) ∧
  BatchCash.total x.1.ledger.book =
    BatchCash.total a.history.1 + sum Row.extinguished zs + sum Row.remaining zs ∧
  sum Row.repaid zs + sum Row.excess zs = sum Row.later zs ∧
  sum Row.repaid zs + sum Row.remaining zs = sum Row.acquired zs ∧
  sum Row.extinguished zs + sum Row.remaining zs + sum (fun z => z.2 .unapplied) rs =
    sum (fun e => e.payment.cash) (events plan ids)

theorem agree (w : Witness (BatchMixedPayments.model src cut reading plan s req docs) a (rs,x)) :
    reconciled follow plan docs a rs x := by
  obtain ⟨proof,cap,money⟩ := together follow _ _ plan src cut reading _ rs
    w.1.1.2.1 w.1.2.1 w.1.2.2
  have balance := BatchCash.final_balance s req cut (events plan (BatchWires.unique docs))
    a rs x ⟨w.1.1,w.2⟩
  obtain ⟨done,later,received⟩ := totals _ cap
  refine ⟨proof,cap,?_,later,received,?_⟩
  · rw [Nat.add_assoc,done]
    rw [← money,← Nat.add_assoc] at balance
    exact Nat.add_right_cancel balance
  · rw [done,money]

theorem realizable (h : (BatchMixedPayments.model src cut reading plan s req docs).admissible a) :
    ∃ ys y, Witness (BatchMixedPayments.model src cut reading plan s req docs) a (ys,y) ∧
      ∀ payments, reconciled payments plan docs a ys y := by
  obtain ⟨⟨ys,y⟩,w⟩ := BatchMixedPayments.realizable src cut reading plan s req docs a h
  exact ⟨ys,y,w,fun payments => agree payments plan src cut reading s req docs a ys y w⟩

theorem once (xs ys : List String) (key : String) (mem : key ∈ xs) :
    book follow plan (BatchWires.unique (xs ++ key :: ys)) rs =
      book follow plan (BatchWires.unique (xs ++ ys)) rs := by
  rw [BatchStatement.repeat_id xs ys key mem]

end Obligations.Audit.BatchTitleBook
