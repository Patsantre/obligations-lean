import Audit.BookRecoupTest
namespace Obligations.Audit.BookRecoup
open BookBeneficiary
open BookExpenseLink (recourse evidence)
open BookUnified (burden contribution ledger105)
open BookBankGap (actual)
open BookAuthorArchive (Journal Queries asks)
open BookCoercion (Reading)
open IndependentGuarantee.BeneficiaryLiability (Causation)
set_option maxRecDepth 8192
set_option maxHeartbeats 3600000

open Damages
open Surety (Moment)
def ref (victim : String) : Ref String String :=
  ⟨"г","т","необоснованное требование","фонд",victim,BookBank.arrived ledger105⟩

def item (k : String) (n : Nat) : Head String :=
  ⟨k,⟨15,1⟩,.decided true ⟨16,1⟩,.actual (.established n actual.cut)⟩

def file (victim : String) (a b : Nat) : File String String :=
  {ref := ref victim,market := {place := "Тула",currency := "RUB"},completeThrough := actual.cut,
   heads := [item "выплата" a,item "кредит" b]}

def credit (victim k : String) (amount : Nat) : Receipt String String :=
  ⟨ref victim,k,"RUB",actual.cut,actual.cut,.restored k,amount⟩

def remaining (victim : String) (a b x y : Nat) :=
  ((file victim a b).assessLoss
    [credit victim "выплата" x,credit victim "кредит" y] actual.cut actual.cut).map Loss.net

theorem formula (victim : String) (a b x y : Nat) :
    remaining victim a b x y = .ok ((a-x)+(b-y)) := by
  change Except.ok ((0+a+b)-(0+min a (0+x)+min b (0+y))+0-0) =
    (Except.ok ((a-x)+(b-y)) : Except (Issue String) Nat)
  congr 1
  omega

def residual (b p e : Nat) (cs : List Credit) (u v : Nat) :=
  let z := last start cs
  remaining ledger105.contract.bank b 0 z.bank 0 = .ok u ∧
    remaining ledger105.principal p e z.principal z.expense = .ok v

theorem amounts (b p e : Nat) (cs : List Credit) (u v : Nat) :
    residual b p e cs u v ↔
      u = b - (last start cs).bank ∧ v = p - (last start cs).principal + (e - (last start cs).expense) := by
  simp only [residual,formula,Except.ok.injEq,Nat.sub_zero,Nat.add_zero]
  exact and_congr eq_comm eq_comm

end Obligations.Audit.BookRecoup
