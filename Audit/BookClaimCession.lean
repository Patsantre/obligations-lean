import Audit.BookClaimFrameFamily
import Audit.BookLettersTests
import Audit.BookRemitPool
import Audit.BookPointClaimsTitle
namespace Obligations.Audit.BookClaimCession
open ClaimTransfer
open BookUnified (ledger105)
open BookPointLinks (Receipt paid)

def deal (buyer : String) : Proposal String String :=
  { id := "cession", move := ⟨ledger105.debt,ledger105.principal,ledger105.beneficiary,buyer,⟨10,0⟩⟩,
    route := .agreement true true }

abbrev Letter := Notice String String
def start : Review String String := {advice := {notifiedPayee := ledger105.beneficiary}}
def report (buyer : String) (yes : Bool) : LinkReport String String :=
  ⟨(deal buyer).id,buyer,yes,true,yes,false⟩
def address (buyer : String) (n : Letter) (t : Surety.Moment) : Option String :=
  match n.state (deal buyer) t with
  | .ok .absent => some (start.read (report buyer false)).advice.notifiedPayee
  | .ok .effective => some (start.read (report buyer true)).advice.notifiedPayee
  | _ => none

variable (buyer : String) (n : Letter) (t : Surety.Moment)
theorem notified (h : n.state (deal buyer) t = .ok .effective) :
    address buyer n t = some buyer := by
  have e := BookLetters.boundary start [] [] (report buyer true) rfl (by simp)
  rw [address,h]
  exact congrArg (fun a : Advice String String => some a.notifiedPayee) e

theorem unrelated (a : n.sender ≠ ledger105.beneficiary) (b : n.sender ≠ buyer) :
    address buyer n t = some ledger105.beneficiary := by
  rw [address,BookPointClaims.outsider n (deal buyer) t a b]
  rfl

def instructed (rs : List Receipt) :=
  ∀ r ∈ rs, address buyer n r.whenPaid = some r.recipient

def original (r : Receipt) := r.recipient == ledger105.beneficiary
def direct (r : Receipt) := !original r
def lots (rs : List Receipt) : List AtOld :=
  (rs.filter original).map fun r => {credited := r.amount}

theorem splitPaid (rs : List Receipt) :
    paid original rs + paid direct rs = paid (fun _ => true) rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih => cases h : original r <;> simp [paid,direct,h] <;> omega

theorem due (rs : List Receipt) (z : Nat) :
    BookRemit.Feasible .all (lots rs) z ↔ z = paid original rs := by
  rw [BookRemit.exact]
  have eq : ∀ f : AtOld → Nat, f = (fun _ => 0) ∨ f = AtOld.possibleAssigned →
      BookRemit.bound .all f (lots rs) = paid original rs := by
    rintro f (rfl|rfl) <;> induction rs with
    | nil => rfl
    | cons r rs ih =>
      unfold lots at *
      cases h : original r <;> simp [List.filter,h,BookRemit.bound,AtOld.owed,
        AtOld.forwarded,CollectionRule.share,paid,ih]
  rw [eq _ (.inl rfl),eq _ (.inr rfl)]
  omega

end Obligations.Audit.BookClaimCession
