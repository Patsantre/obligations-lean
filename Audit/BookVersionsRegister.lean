import Audit.BookVersionsExact
namespace Obligations.Audit.BookFill.Versions
open Consistency Composition BookReadings BookChronology Identity Documents
open ParagraphFields BookPropagation
variable {P I : Type} [DecidableEq P] {r : Profile}

open Origin Events Sales.Timed Paragraphs BookSuretyPayment
variable (s : Source P r)

structure Register (P : Type) where
  court : CourtId P × Question → Option Nat
  bank : BankId P × Question → Nat

def courtRef := (courtKey s,query s.book [] relief)
def bankRef := (bankKey s.bank,query s.book [] bank20)

variable (reg : Register P)
def share :=
  min (BookBankGap.hi (docs s).bank)
    (max (BookBankGap.lo (docs s).bank) (reg.bank (bankRef s)))

def reflects :=
  s.penalty = reg.court (courtRef s) ∧
  ∀ n, s.difference = some n → (share s reg : Int) = n + fee s

def pick := Choice.mk (share s reg) (fee s,fee s)

theorem legal (read : reflects s reg) : Documents.allowed (docs s) (pick s reg) := by
  obtain ⟨x,h⟩ := Universal.viable s
  have cap := ((amount_exact ..).mp h).1
  apply (amount_exact ..).mpr
  exact ⟨⟨Nat.le_min.mpr ⟨Nat.le_trans cap.1 cap.2,Nat.le_max_left ..⟩,Nat.min_le_left ..⟩,
    rfl,read.2⟩

variable (src : I → Source P r)

theorem shared (ok : ∀ i, reflects (src i) reg) :
    consistent (inputs src) (linkedTopic (books src) (ties src)) (fun i => pick (src i) reg) := by
  refine ⟨fun i => legal _ _ (ok i),?_⟩
  intro i j
  refine ⟨?_,?_,fun h => congrArg (fun n => (n,n)) (fee_equal src i j h)⟩
  · intro h
    have e : courtRef (src i) = courtRef (src j) := Prod.ext h.1 h.2
    exact (ok i).1.trans ((congrArg reg.court e).trans (ok j).1.symm)
  intro h
  have e := (same_question ..).mpr h
  obtain ⟨l,u⟩ := same_bounds src i j e
  have ref : bankRef (src i) = bankRef (src j) := e
  change share (src i) reg = share (src j) reg
  unfold share
  unfold inputs at l u
  rw [l,u,ref]

end Obligations.Audit.BookFill.Versions
