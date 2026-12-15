import Audit.BookNoticeLetter
namespace Obligations.Audit.BookEarlySale
open Surety BookFill BookFill.ChargeTests ClaimTransfer Consistency Composition
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

variable {K P : Type} [DecidableEq K] [DecidableEq P]
def strangers (q : Proposal K P) (xs : List (Notice K P)) :=
  ∀ n ∈ xs, n.sender ≠ q.move.fromParty ∧ n.sender ≠ q.move.toParty

theorem ignorePrefix (q : Proposal K P) (t : Moment) (xs ys : List (Notice K P))
    (proofs : List (TransferProof K P)) (h : strangers q xs) :
    noticeResults (xs ++ ys) q t proofs = noticeResults ys q t proofs := by
  induction xs with
  | nil => rfl
  | cons n xs ih =>
    obtain ⟨a,b⟩ := h n (by simp)
    rw [List.cons_append,ignoreStranger q t n a b]
    exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem sameInstruction (q : Proposal K P) (t : Moment) (xs ys : List (Notice K P))
    (proofs : List (TransferProof K P)) (h : strangers q xs) :
    noticeAt (xs ++ ys) q t proofs = noticeAt ys q t proofs := by
  unfold noticeAt
  rw [ignorePrefix q t xs ys proofs h]

variable (p : ConsecutivePayments K P) (d : Distribution) (m : Resale K P)
  (day : Nat) (cut : Moment) (g : DealFacts K P)
set_option quotPrecheck false
local notation "Q" => ((titleFile p d m cut g).proposal)
local notation "N" => sentNotice Q m.delivered m.buyer m.proved m.elapsed
local notation "L" => ((letter p m).history)

def readNotice (q : Proposal K P) (t : Moment) (elapsed : Bool) (n : Notice K P)
    (tail : List (LinkReport K P)) :=
  (fromLetter q t elapsed n).map fun first => readLetters q.move.fromParty (first :: tail)

theorem noticeWitness (deal : ResaleOK p d m day cut)
    (extra : List (LinkReport K P)) (quiet : ∀ r ∈ extra, r.notified = false)
    (v : Advice K P) :
    Witness AssignmentNoticeConsistency.model (letter p m) v ↔
      readNotice Q m.delivered m.elapsed N extra = .ok v := by
  unfold readNotice
  rw [noticeInput p d m day cut g deal,letter_exact]
  change _ ↔ Except.ok (ε := ClaimTransfer.Issue)
    (readLetters p.opening.terms.surety ((L).last :: extra)) = Except.ok v
  rw [letterOutcome p m extra quiet,Except.ok.injEq,eq_comm]

def noticeLedger (d : Distribution) :=
  let file := titleFile limited d provedIV endDate enteredIV
  {file with notices := [buyerNotice d]}

def timeline (d : Distribution) :=
  let q := (noticeLedger d).proposal
  ∀ xs, strangers q xs →
    noticeAt (xs ++ [buyerNotice d]) q enteredIV.received = .ok .absent ∧
    noticeAt (xs ++ [buyerNotice d]) q provedIV.delivered = .ok .effective ∧
    noticeAt (xs ++ [buyerNotice d]) q enteredIV.paidOn = .ok .effective

theorem letterSchedule (d : Distribution) : timeline d := by
  intro xs h
  rw [sameInstruction _ enteredIV.received _ _ _ h,sameInstruction _ provedIV.delivered _ _ _ h,
    sameInstruction _ enteredIV.paidOn _ _ _ h]
  exact ⟨rfl,rfl,rfl⟩

theorem samePosting (d : Distribution) :
    (noticeLedger d).atTime enteredIV.received =
      (titleFile limited d provedIV endDate enteredIV).atTime enteredIV.received := by
  rfl

end Obligations.Audit.BookEarlySale
