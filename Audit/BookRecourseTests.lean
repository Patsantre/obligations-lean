import Audit.BookRecourseExcess
namespace Obligations.Audit.BookRecourse
open IndependentGuarantee IndependentGuarantee.Cover
variable {K P : Type}

def one : Line := ⟨140,100,115,130⟩
def two : Line := ⟨160,100,150,150⟩
def three : Line := ⟨160,100,120,140⟩

theorem limits :
    lower .full [one,two] = 30 ∧ check .full [one,two] 30 = true ∧
    check .full [one,two] 31 = false ∧
    check .full [one,three] (lower .full [one,three]) = false ∧
    check .full [one] 30 = true ∧ check .full [three] 40 = true := by decide

theorem models (paid conforms due : Nat) :
    covered .none 0 ⟨paid,conforms,0,due⟩ = 0 ∧
    covered .full 0 ⟨paid,conforms,0,due⟩ = min paid conforms := by
  simp [formula,Share.amount,base,floor]

theorem consent (x : Line) :
    covered .full 0 x = min x.paid (max x.conforms x.approved) := by
  simp [formula,Share.amount,base,floor]; omega

theorem aggregate (xs : List Item) :
    openAmount xs = sum Item.allowed xs - sum Item.refunded xs ↔
      surplus xs = 0 ∨ openAmount xs = 0 := by
  have := conservation xs
  omega

end Obligations.Audit.BookRecourse
