import Obligations.StatutoryTransfer
import Obligations.Consistency

namespace Obligations.Audit.StatutoryFundingConsistency
open ClaimTransfer ClaimTransfer.Statutory Consistency
open Surety (Moment)

structure Payment (K P I : Type) where
  proposal : Proposal K P
  instrument : K
  receiptId : K
  item : I
  gross : Nat
  allocated : Option Nat
  balance : Nat

private def receipt (h : Payment K P I) : Credit K P I :=
  let p := h.proposal
  ⟨h.receiptId,p.id,p.move.right,h.instrument,p.move.toParty,p.move.fromParty,
   h.item,p.move.effective,h.gross,h.allocated⟩

private def records (h : Payment K P I) (copies : Nat) : Receipts K P I :=
  {entries := receipt h :: List.replicate copies (receipt h),completeThrough := some h.proposal.move.effective}

variable [DecidableEq K] [DecidableEq P] [DecidableEq I]

private theorem filter_same {α : Type} (x : α) (p : α → Bool) (n : Nat) (ok : p x = true) :
    (List.replicate n x).filter p = List.replicate n x := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate,List.filter,ok,ih]

private theorem copies_once {α : Type} [DecidableEq α] (x : α) (n : Nat) :
    (x :: List.replicate n x).eraseDups = [x] := by
  have rest (k : Nat) : List.eraseDups.loop (List.replicate k x) [x] = [x] := by
    induction k with
    | zero => rfl
    | succ k ih => simpa [List.replicate,List.eraseDups.loop,List.elem] using ih
  exact rest n

private def amount (h : Payment K P I) : Except Problem Nat :=
  match h.allocated with
  | none => .error .allocation
  | some n => if n ≤ h.gross then .ok n else .error .allocation

theorem credit_once (h : Payment K P I) (copies : Nat) (asOf : Moment)
    (known : asOf.before h.proposal.move.effective = false) (positive : h.gross ≠ 0) :
    (records h copies).principal h.proposal h.instrument h.item asOf = amount h := by
  let row := receipt h
  let keep := fun x : Credit K P I => x.deal = h.proposal.id && x.right = h.proposal.move.right &&
    x.instrument = h.instrument && !asOf.before x.credited
  have yes : keep row = true := by simp [keep,row,receipt,known]
  have filtered : ((records h copies).entries.filter keep).eraseDups = [row] := by
    change ((row :: List.replicate copies row).filter keep).eraseDups = [row]
    rw [List.filter_cons,if_pos yes,filter_same row keep copies yes,copies_once]
  have self : h.proposal.move.effective.before h.proposal.move.effective = false := by simp [Surety.Moment.before]
  unfold Receipts.principal
  dsimp only
  rw [show ((records h copies).entries.filter _).eraseDups = [row] from filtered]
  cases part : h.allocated with
  | none =>
    simp [records,row,receipt,Option.any,self,positive,part,amount,List.forIn,List.forIn.loop,
      pure,Except.pure,bind,Except.bind,throw,MonadExceptOf.throw] <;> rfl
  | some n =>
    by_cases cap : n ≤ h.gross <;>
      simp [records,row,receipt,Option.any,self,positive,part,amount,List.forIn,List.forIn.loop,
        cap,Nat.not_lt.mpr,pure,Except.pure,bind,Except.bind,throw,MonadExceptOf.throw] <;> try rfl
    simp [Nat.lt_of_not_ge cap]

private def splitPayment (h : Payment K P I) (copies : Nat) (asOf : Moment) :
    Except Problem (Nat × Nat) := do
  let paid ← (records h copies).principal h.proposal h.instrument h.item asOf
  let d ← ((statutoryScope (.amount paid) .ordinary).divide h.balance true h.proposal.consented).mapError Problem.account
  return (d.assigned,h.balance-d.assigned)

private def lawful (h : Payment K P I) (v : Nat × Nat) : Prop :=
  ∃ n, h.allocated = some n ∧ n ≤ h.gross ∧ v.1 + v.2 = h.balance ∧
    v.1 ≤ n ∧ (v.1 = n ∨ v.2 = 0)

theorem split_iff (h : Payment K P I) (copies : Nat) (asOf : Moment) (v : Nat × Nat)
    (known : asOf.before h.proposal.move.effective = false) (positive : h.gross ≠ 0) :
    splitPayment h copies asOf = .ok v ↔ lawful h v := by
  simp only [splitPayment,credit_once h copies asOf known positive]
  cases part : h.allocated with
  | none => simp [amount,lawful,part,bind,Except.bind]
  | some n =>
    by_cases cap : n ≤ h.gross <;> cases v <;>
      simp [amount,lawful,part,cap,fundedAmount,bind,Except.bind,Except.mapError,pure,Except.pure] <;> omega

inductive Finding where
  | posted (value : Except Problem (Nat × Nat))
  | distribution (assigned retained : Nat)
  | allocationMissing

def model : Model (Payment K P I) Unit Nat Unit Finding (Except Problem (Nat × Nat)) where
  admissible a := a.cut.before a.history.proposal.move.effective = false ∧ a.history.gross ≠ 0
  possible a o := (∀ v, o = .ok v ↔ lawful a.history v) ∧
    (o = .error .allocation ↔ ¬ ∃ v, lawful a.history v)
  derives a copies _ f := match f with
    | .posted v => v = splitPayment a.history copies a.cut
    | .distribution n m => lawful a.history (n,m)
    | .allocationMissing => ¬ ∃ v, lawful a.history v
  satisfies o _ f := match f with
    | .posted v => v = o
    | .distribution n m => o = .ok (n,m)
    | .allocationMissing => o = .error .allocation
  gap _ _ := False

theorem funding_realizable : JointlyRealizable (model (K := K) (P := P) (I := I)) := by
  intro a ⟨known,positive⟩
  let h := a.history
  have same (copies : Nat) : splitPayment h copies a.cut = splitPayment h 0 a.cut := by
    simp only [splitPayment,credit_once _ _ _ known positive]
  have ok := fun v => split_iff h 0 a.cut v known positive
  have err : splitPayment h 0 a.cut = .error .allocation ↔ ¬ ∃ v, lawful h v := by
    constructor
    · intro failed ⟨v,hv⟩
      have success := (ok v).mpr hv
      rw [failed] at success; contradiction
    · intro absent
      unfold splitPayment
      rw [credit_once h 0 a.cut known positive]
      cases part : h.allocated with
      | none => simp [amount,part,bind,Except.bind]
      | some n =>
        by_cases cap : n ≤ h.gross
        · exact (absent ⟨(min n h.balance,h.balance-min n h.balance),n,part,cap,by dsimp; omega⟩).elim
        · simp [amount,part,cap,bind,Except.bind]
  refine ⟨_,⟨ok,err⟩,?_⟩
  intro copies _ f rule
  cases f with
  | posted v => exact rule.trans (same copies)
  | distribution n m => exact (ok _).mpr rule
  | allocationMissing => exact err.mpr rule

theorem funding_compatible : Compatible (model (K := K) (P := P) (I := I)) :=
  joint_implies_compatible _ funding_realizable

end Obligations.Audit.StatutoryFundingConsistency
