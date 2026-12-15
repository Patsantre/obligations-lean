import Audit.BookIndemnityReport
namespace Obligations.Audit.BookIndemnity
open EvidenceCopies
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 512
open BookFill BookFill.Intake BookSetoffIntake BookPositive
open BookSemantic (Input)
variable {I K B T : Type} [DecidableEq B] [DecidableEq T]
variable (zs : I → Desk.Form String B) (held : I → Bool) (keys : I → K)
  (docs : I → Evidence String T) (a : Input) (d : Int)

structure Voucher where
  receipt : String
  pool : String
  eligible : Nat
  credited : Option Nat
  deriving DecidableEq

variable (notes : Option I → Voucher)

def payment (k : Events.BankId String) (paid : Nat) (v : Voucher) : Line :=
  ⟨v.receipt,⟨k,paid,v.pool,v.eligible⟩,v.credited⟩

def first (v : Voucher) :=
  payment BookCaseKey.primary.bank BookCashBankTests.over.paid v

def read : Option I → Line
  | none => first (notes none)
  | some i => payment (BookCaseKey.fromForm (zs i)).bank (zs i).bank.ledger.contract.paid (notes (some i))

def restored (ps : I → Packet String B) : Option I → Line
  | none => first (notes none)
  | some i => payment (BookCaseKey.receipt (ps i)).bank (ps i).bank.ledger.contract.paid (notes (some i))

theorem received (ps : I → Packet String B) (ok : ∀ i, validForm (ps i) (zs i)) :
    restored notes ps = read zs notes := by
  funext i
  cases i with
  | none => rfl
  | some i =>
    have eq : (ps i).bank.ledger.contract.paid = (zs i).bank.ledger.contract.paid :=
      congrArg (fun v : Desk.Form String B => v.bank.ledger.contract.paid) (ok i).1.1
    simp only [restored,read,BookCaseKey.from_receipt _ _ (ok i),eq]

def represents (f : Option I → Line) (xs : Book) := ∀ r, r ∈ xs ↔ ∃ i, f i = r

def entries (ids : List I) := (BookCaseKey.withBase ids).map (read zs notes)

theorem entries_exact (ids : List I) (cover : ∀ i, i ∈ ids) :
    represents (read zs notes) (entries zs notes ids) := by
  have all (i : Option I) : i ∈ BookCaseKey.withBase ids := by
    cases i <;> simp [BookCaseKey.withBase,cover]
  intro x
  simp only [entries,List.mem_map,all,true_and]

theorem consistent_book (f : Option I → Line) (xs ys : Book)
    (left : represents f xs) (right : represents f ys) : sameFiles xs ys :=
  fun x => (left x).trans (right x).symm

end Obligations.Audit.BookIndemnity
