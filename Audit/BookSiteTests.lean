import Audit.BookSiteTable
namespace Obligations.Audit.BookSite
open Consistency Composition

open BankPayment WireConsistency WireBook PaymentAllocation PaymentComponents DesignatedPayment
variable {K P I B L : Type} {s : Sales K P I} [DecidableEq B]

open BookWireTests (sales opening)
def officeA : Destination Nat String Nat := ⟨1,"Пермь",120⟩
def officeB : Destination Nat String Nat := ⟨1,"Пермь",121⟩
def switchAccount : Move (Destination Nat String Nat) :=
  ⟨officeA,⟨officeB,by decide,4,.creditor⟩,none,7⟩
def localWire : Wire Nat String := ⟨1,1,"Пермь",none,some 5⟩

theorem internal :
    guardedDay switchAccount 4 officeA localWire .sarbash = none ∧
    guardedDay switchAccount 4 officeB localWire .sarbash = some none ∧
    guardedDay switchAccount 4 officeB localWire .plenum54 = some (some (some 5)) ∧
    riskCase switchAccount 4 officeA true true true true = some .creditor :=
  ⟨rfl,rfl,rfl,rfl⟩

def book (same other : Nat) : Book sales Nat String :=
  {BookWireTests.w with rows := [
    ⟨"внутренний",.first,localWire,same,0⟩,
    ⟨"внешний",.first,⟨1,2,"Москва",some 6,some 7⟩,other,0⟩]}

theorem separate :
    safeBalance (book 500 2150) 5 .first = none ∧
    safeBalance (book 500 2150) 5 .second = some ⟨0,0,100,0⟩ ∧
    safeBalance (book 500 2150) 6 .first = some ⟨0,0,0,0⟩ ∧
    lower (book 500 2150) 6 .first = 2150 ∧ upper (book 500 2150) 6 .first = 2650 :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

def there : Move Nat := ⟨1,⟨2,by decide,3,.creditor⟩,some 2,7⟩
def back : Move Nat := ⟨2,⟨1,by decide,6,.debtor⟩,none,11⟩

theorem return_move :
    chain 1 0 [there,back] ∧ location 1 5 [there,back] = 2 ∧
    location 1 6 [there,back] = 1 ∧ charge .creditor 6 [there,back] = 7 ∧
    charge .debtor 6 [there,back] = 11 ∧ total 6 [there,back] = 18 :=
  ⟨⟨rfl,by decide,rfl,by decide,trivial⟩,rfl,rfl,rfl,rfl,rfl⟩

end Obligations.Audit.BookSite
