import Audit.BookPriorJoint
namespace Obligations.Audit.BookPrior
open EvidenceCopies
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 512
open BookIndemnity

open BookSync (history freeze key file)
def earlier (n : Nat) : Line :=
  ⟨"C",⟨("банк","г-0","т","поставка","наследник","фонд",⟨15,3⟩),450,"цена",n⟩,none⟩
def test (d : Int) (prior : Nat) (xs : Book) (y : Option Nat) :=
  check105 (BookCaseKey.second 15) (freeze false) key file history d
    (receipts (some 140) y) (ledger prior) xs [()]

theorem replay (a : Accounts) (old now : Book) (x y : Line) (hx : x ∈ old) (hy : y ∈ now)
    (same : x.key = y.key ∨ x.body.bank = y.body.bank) : verifyPrior a old now = false := by
  cases e : verifyPrior a old now with
  | false => rfl
  | true =>
    obtain ⟨_,_,sep,_⟩ := (prior_exact ..).mp e
    exact False.elim (same.elim (sep x hx y hy).1 (sep x hx y hy).2)

def small (p : Nat) (xs : Book) := verifyPrior (ledger p) xs [left none,right none]

theorem examples :
    small 50 [earlier 50,earlier 50] = true ∧
    small 50 [] = false ∧
    small 50 [{earlier 50 with key := "A"}] = false ∧
    small 50 [{earlier 50 with body := {(earlier 50).body with bank := (left none).body.bank}}]
      = false ∧
    small 0 [] = true := by decide

end Obligations.Audit.BookPrior
