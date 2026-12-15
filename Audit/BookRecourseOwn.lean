import Audit.BookRecourseCommon
namespace Obligations.Audit.BookRecourse
open IndependentGuarantee IndependentGuarantee.Cover
variable {K P : Type}

def instrument := BookPromise.promise
def payment : Settlement String String :=
  ⟨"банк",⟨"г","т","фонд","RUB",⟨14,1⟩,100,some true⟩⟩

def book (limit consent : Nat) : Account String String :=
  {agreement := some ⟨"г","наследник","банк",⟨13,1⟩,{ownLiability := .upTo limit}⟩,
   settlements := [("платёж",payment)],
   consents := [⟨"г","банк","наследник","платёж",⟨15,1⟩,consent⟩]}

def ownPaid (limit consent : Nat) :=
  ((book limit consent).liability instrument "RUB" ⟨16,1⟩).map LiabilityBalance.allowed

theorem own_formula (limit consent : Nat) :
    ownPaid limit consent = .ok (max (min limit 100) (min consent 100)) := by
  have eq : ownPaid limit consent =
      .ok (0 + max (min limit 100) (min (max 0 consent) 100)) := by rfl
  rw [eq]
  simp

theorem analogous (limit consent : Nat) :
    ownPaid limit consent = .ok (covered .none limit ⟨100,0,consent,0⟩) := by
  rw [own_formula,formula]
  simp [Share.amount,base,extra,floor,Nat.max_comm,Nat.min_comm]

def account (n : Nat) :=
  let a := book 30 40
  ({a with refunds := [("возврат",⟨"платёж",⟨16,1⟩,n⟩)]}).liability instrument "RUB" ⟨17,1⟩

theorem overpaid :
    account 35 = .ok ⟨100,40,35,5⟩ ∧ account 60 = .ok ⟨100,40,60,0⟩ ∧
    account 101 = .error .refund := by exact ⟨rfl,rfl,rfl⟩

end Obligations.Audit.BookRecourse
