import Audit.BookWireDetails
import Audit.BookLossReviewTests

namespace Obligations.Audit.BookWireTests
open Consistency Composition PaymentAllocation DesignatedPayment WireConsistency WireBook BookWires
open BookPayments BookReadings BookPaymentLiabilityTests BookSanctionTests BookLossTests
open BookLossReviewTests

def sales : Sales String String Nat :=
  ⟨"К","Д",⟨"поставка",1,21,1,.unsecured⟩,⟨"другая",2,1,4,.unsecured⟩,by decide⟩

def opening : Accounts sales :=
  ⟨⟨b,by decide,by decide⟩,{costs := 30,useInterest := 20},{}⟩

def one : Entry String Nat String :=
  ⟨"первый",.first,⟨1,2,"Москва",some 1,some 2⟩,150,9⟩
def two : Entry String Nat String :=
  ⟨"второй",.first,⟨1,2,"Москва",some 2,some 4⟩,1000,3⟩
def later : Entry String Nat String :=
  ⟨"будущий",.second,⟨1,2,"Москва",some 5,some 6⟩,200,7⟩
def pendingWire : Entry String Nat String :=
  ⟨"в пути",.first,⟨1,2,"Москва",none,none⟩,300,5⟩

def w : Book sales Nat String :=
  ⟨opening,fun _ => "адрес",.sarbash,"рубль",fun i => (BookPaymentLiabilityTests.key i).duty,
    [one,two,later,pendingWire]⟩

theorem read : route w h = some [first,second] := rfl
theorem compiled : compile c h start (principal w.opening.debt) (events w h) = .ok rs := rfl

theorem scope : inScope w c h sarbash afterReview := by
  refine ⟨⟨rfl,?_,rfl,rfl⟩,rfl,rfl,rfl,rfl,?_⟩
  · intro i; cases i <;> rfl
  · intro x _; rfl

abbrev model := joined w c h start rs sarbash "просрочка" afterReview policy (cap false false) j losses

theorem admitted : model.admissible BookPaymentLiabilityTests.atDate :=
  ⟨⟨(BookLoss.limited_valid _ _ _ _ _ _ _ compiled _ _ _ _ _).mpr
    ⟨BookLossReviewTests.ok,applicable false false⟩,BookLossReviewTests.aligned,rfl,rfl,original⟩,
    rfl,scope⟩

theorem all : ∃ out, Witness model BookPaymentLiabilityTests.atDate out ∧
    details w h.cut.day w.opening w.rows (out.2 h.cut.day) [first,second] ∧
    ((out.2 1).debt .first).principal = 2000 ∧ ((out.2 2).debt .first).principal = 1000 ∧
    ((out.2 4).debt .second).principal = 100 ∧ ((out.2 5).debt .second).principal = 0 := by
  obtain ⟨out,v⟩ := BookWires.joint w c h start rs sarbash compiled "просрочка" afterReview
    policy (cap false false) j losses _ admitted
  have l := (bank_iff w c h sarbash afterReview _).mp ((Composition.witness_iff ..).mp v).2.1
  refine ⟨out,v,ledger_details w h _ l,?_,?_,?_,?_⟩ <;> rw [exact_balance w _ _ l] <;> rfl

def internal : Book sales Nat String :=
  {w with rows := [{one with wire := {one.wire with payerBank := 2}}]}

example : route internal h = none ∧ ¬ ∃ book, WireBook.Ledger internal book :=
  ⟨rfl,(missing internal h).mp rfl⟩

example : route {internal with reading := reading plenum54} h =
    some [⟨⟨2,0⟩,100,.atPayment .first⟩] := rfl

example : route {w with rows := [pendingWire]} h = some [] := rfl

end Obligations.Audit.BookWireTests
