import Audit.BookCoincideReorganization
namespace Obligations.Audit.BookCoincide
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 512
open BookParties ClaimTransfer ClaimTransfer.Statutory
open Surety (Moment)
variable {K P I A : Type}

open Death

def amount : Arrears P → Nat
  | .noneDue => 0
  | .claim _ n | .awaitingApplicants n | .estate n | .identityUnresolved n |
    .extinguishedByIdentity n => n

def charge [DecidableEq P] (payer : P) : Arrears P → Nat
  | .claim who n => if payer = who then 0 else n
  | _ => 0

def reserved [DecidableEq P] (payer : P) : Arrears P → Nat
  | .claim who n => if payer = who then n else 0
  | .awaitingApplicants n | .estate n | .identityUnresolved n => n
  | _ => 0

def ended : Arrears P → Nat
  | .extinguishedByIdentity n => n
  | _ => 0

theorem accounts [DecidableEq P] (payer : P) (z : Arrears P) :
    charge payer z + reserved payer z + ended z = amount z ∧
    (payable payer z = [] ↔ charge payer z = 0) := by
  cases z <;> simp [payable,charge,reserved,ended,amount,demand]
  split <;> simp_all

theorem due_amount [DecidableEq P] (payer who : P) (n : Nat) (rule : IdentityRule) :
    amount (Arrears.forRecipient payer who n rule) = n ∧
    (charge payer (Arrears.forRecipient payer who n rule) = if payer = who then 0 else n) ∧
    ended (Arrears.forRecipient payer who n rule) =
      (if payer = who ∧ rule = .ordinary then n else 0) := by
  by_cases e : payer = who <;> cases rule <;> simp [Arrears.forRecipient,charge,amount,ended,e]

def total (xs : List (Confusion.Share P)) := xs.foldr (fun x n => x.remaining + n) 0

def retained [DecidableEq P] (xs : List (Confusion.Share P)) :=
  xs.filter fun x => decide (x.debtor = x.creditor)

theorem shares [DecidableEq P] (out : Confusion.UnionResult P) :
    total (disclosed out) + total (retained out.shares) + out.extinguished =
      total out.shares + out.extinguished := by
  apply congrArg (· + out.extinguished)
  unfold disclosed retained total
  induction out.shares with
  | nil => rfl
  | cons x xs ih =>
    by_cases e : x.debtor = x.creditor <;> simp [e] at ih ⊢ <;> omega

end Obligations.Audit.BookCoincide
