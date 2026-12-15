import Audit.BookForfeitTable
namespace Obligations.Audit.BookForfeit
open Penalty CurrencyClause
variable {K P : Type}

def rent (r : Liability) : Incident Nat Nat :=
  ⟨7,0,1,.contract,fun _ => some 1000,fun _ => r⟩
def rate : Tariff := ⟨0,100,none⟩
def term (t : Tariff) : Clause Nat :=
  { debtId := 7, form := .signedDocument, agreedForThisBreach := true, tariff := t }

theorem rent_example :
    (rent .liable).accrued none (some (term rate)) ⟨1,none⟩ 3 = .ok (some ⟨.contract,30⟩) ∧
    (rent .liable).accrued none (some (term ⟨7,0,none⟩)) ⟨1,none⟩ 3 = .ok (some ⟨.contract,7⟩) ∧
    (rent .liable).accrued none (some {term rate with agreedForThisBreach := false})
      ⟨1,none⟩ 3 = .ok none := by exact ⟨rfl,rfl,rfl⟩

theorem excuses :
    (rent (liability .fault true false false)).accrued none (some (term rate))
      ⟨1,none⟩ 3 = .ok (some ⟨.contract,0⟩) ∧
    (rent (liability .businessDefault false true false)).accrued none (some (term rate))
      ⟨1,none⟩ 3 = .ok (some ⟨.contract,0⟩) ∧
    (rent (liability .businessDefault true false false)).accrued none (some (term rate))
      ⟨1,none⟩ 3 = .ok (some ⟨.contract,30⟩) := by exact ⟨rfl,rfl,rfl⟩

theorem gap : ¬ ∃ m, charge (rent .unknown) rate ⟨1,none⟩ 1 m = 50000 := by
  rw [← reachable]
  decide

def first : Record := ⟨⟨1,none⟩,1,29000⟩
def second : Record := ⟨⟨1,none⟩,2,0⟩
def uncertain (rs : List Record) : File := ⟨rate,fun _ => .unknown,rs⟩

theorem incompatible :
    checkFile (uncertain [first]) = true ∧ checkFile (uncertain [second]) = true ∧
    checkFile (uncertain [first,second]) = false ∧
    checkFile (uncertain [first,{second with expected := 29000}]) = true := by decide

end Obligations.Audit.BookForfeit
