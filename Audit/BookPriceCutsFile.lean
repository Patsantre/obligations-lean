import Audit.BookDateCutsComplete
import Audit.BookRemitTests
import Audit.BookPointClaimsTerms
namespace Obligations.Audit.BookPriceCuts
open ClaimTransfer ClaimTransfer.Bargain BookAssetCuts BookPaperCuts BookDateCuts
open BookAssentCuts (Item)
open Surety (Moment)
set_option maxHeartbeats 900000
set_option maxRecDepth 8192
set_option quotPrecheck false

def contract (n : Nat) : Contract Nat Nat Item :=
  {id := 92,version := 1,document := 19,assignor := 4,assignee := 5,
   description := (resale 3).description,basis := .sale (.money 7) (.fixed n),
   closing := .underContract (.notBefore (tick 3))}

def papers (m : Nat) : Facts Nat Nat Item :=
  {completeThrough := last,
   declarations := [⟨92,1,19,.contract,4,5,⟨48,0⟩⟩,⟨92,1,19,.contract,5,4,⟨48,1⟩⟩],
   payments := [⟨92,902,tick 4,⟨1,5,4,.money 7,m,false⟩⟩]}

def value (n m : Nat) : Consideration Item :=
  ⟨some (.money 7),some n,m,if n == 0 then some ⟨48,1⟩ else if n ≤ m then some (tick 4) else none⟩

def settle (c : Contract Nat Nat Item) (f : Facts Nat Nat Item) (cut : Moment) := do
  let some a := c.mutual f.declarations c.document .contract cut | throw Bargain.Problem.chronology
  let v ← c.consideration f a cut last
  let x ← c.release f 101 a cut last v
  let d : Future.Deal Nat Nat Item :=
    {id := c.id,assignor := c.assignor,assignee := c.assignee,agreed := a,
     description := c.description,clock := x.clock,statute := c.statute}
  return (v,x.instrument,d)

variable (n m : Nat)
theorem quoted :
    (contract n).consideration (papers m) ⟨48,1⟩ last last = .ok (value n m) := by
  have raw : (contract n).consideration (papers m) ⟨48,1⟩ last last =
      .ok ⟨some (.money 7),some n,0+m,
        if (some n).any (· ≤ 0+m) then
          (if some n == some 0 then some (⟨48,1⟩ : Moment) else none).orElse (fun _ => some (tick 4))
        else none⟩ := by
    cases n <;> rfl
  rw [raw]
  cases n <;> simp [value,Option.orElse,Option.any]

theorem booked :
    settle (contract n) (papers m) last = .ok (value n m,.contract,resale 3) := by
  have a : (contract n).mutual (papers m).declarations (contract n).document .contract last =
      some ⟨48,1⟩ := rfl
  have b := BookPointClaims.agreed (contract n) (papers m) 101 ⟨48,1⟩ last last (value n m)
    (.notBefore (tick 3)) rfl rfl
  simp only [settle,a,quoted,b,bind,Except.bind,pure,Except.pure]
  rfl

theorem accounting :
    (value n m).balance = some (n-m) ∧ (value n m).excess = some (m-n) ∧
      n + (m-n) = m + (n-m) := BookPointClaims.price (value n m) n rfl

end Obligations.Audit.BookPriceCuts
