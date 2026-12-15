import Audit.BookPriorityClaimTable
namespace Obligations.Audit.BookPriorityClaim
open PluralObligation SolidaryCreditors
variable {n face : Nat}

def dates : Terms 2 := ⟨5,fun _ => 0⟩
def requests : List (Demand 2) := [⟨0,.received 5,true⟩,⟨1,.received 10,true⟩]

theorem sequential :
    direction dates requests 4 = .free ∧ direction dates requests 9 = .one 0 ∧
    direction dates requests 10 = .competing ∧ firstRoute dates requests 10 = .one 0 ∧
    firstRoute dates requests.reverse 10 = .one 0 := by decide

theorem same_day :
    firstRoute dates [⟨0,.received 5,true⟩,⟨1,.deemedDelivered 5,true⟩] 10 = .competing ∧
    direction dates [⟨0,.received 5,true⟩,⟨0,.received 5,true⟩] 10 = .one 0 := by decide

theorem delay :
    let personal : Terms 2 := ⟨5,fun i => if i = 0 then 12 else 0⟩
    let all : Terms 2 := ⟨5,fun _ => 12⟩
    direction personal requests 10 = .one 1 ∧ direction all requests 10 = .free ∧
    direction all requests 12 = .free ∧
    direction all (⟨0,.received 12,true⟩ :: requests) 12 = .one 0 := by decide

theorem incompatible_dates :
    (∃ ds, explains dates requests [⟨5,.one 0⟩] ds) ∧
    (∃ ds, explains dates requests [⟨10,.one 1⟩] ds) ∧
    ¬ ∃ ds, explains dates requests [⟨5,.one 0⟩,⟨10,.one 1⟩] ds := by
  simp only [← feasible_iff]
  decide

def syndicate : Division 3 100 :=
  ⟨fun i => if i = 0 then 30 else if i = 1 then 50 else 20,by decide⟩

theorem capital :
    let s := distribute (⟨1,100⟩ : Receipt 3) syndicate
    s.book.claimAmount 0 = 30 ∧ s.book.claimAmount 1 = 0 ∧ s.book.claimAmount 2 = 20 ∧
    (ledger s [(0,10),(2,20),(0,20)]).book.remaining = 0 := by decide

theorem equal_default (unit : Nat) (i j : Fin n) :
    (distribute (⟨i,n*unit⟩ : Receipt n) (Division.equal n unit)).book.claimAmount j =
      if j = i then 0 else unit :=
  (retained (r := ⟨i,n*unit⟩) (Division.equal n unit)).2 j

theorem release (a : External n face) (i : Fin n) (k : Nat) (paid : a.remaining ≤ k) :
    ∀ j, (a.post i k).claimAmount j = 0 := fun j => receiptClosesAll a i j k paid

end Obligations.Audit.BookPriorityClaim
