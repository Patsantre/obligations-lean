import Audit.ChainSlices
import Audit.SingleBalanceTests

namespace Obligations.Audit.ChainSlicesTests
open ClaimTransfer MixedPriceTests SingleBalanceTests SnapshotBook ChainSlices
open Surety (Moment)

def linked : Denominated String Unit :=
  {price with chain := {price.chain with
    base := {price.chain.base with payments := [
      ⟨"право","новому",⟨2,0⟩,.payAllocated ⟨"Д","Ф",(),80,false⟩ 0⟩,
      ⟨"право","старому",⟨2,1⟩,.payAllocated ⟨"Д","К",(),40,false⟩ 40⟩,early,early]}
    subsequent := [⟨{id := "далее",move := ⟨"право","Д","Т","Ф",⟨2,0⟩⟩,route := .agreement true true},none⟩]
    immediateLinks := [("первая","далее")]}}

def unlinked := {linked with chain := {linked.chain with immediateLinks := []}}

def parts (p : Denominated String Unit) (t : Moment) := do
  let a := (← p.chain.atTime t).account
  let (some g,d) ← p.snapshot t | throw Issue.invalidScope
  let xs ← p.observations t (some g)
  let get := fun (lo hi : Nat) =>
    ((book d).remaining d.target t t (.part ⟨lo,hi⟩)).mapError (fun _ => Issue.conflict)
  let pre ← get 0 g.part.lo
  let sold ← get g.part.lo g.part.hi
  let kept ← get g.part.hi p.chain.base.claim.quantity
  return (g.part.lo,pre,sold,holder t xs g.part,a.holderBalance,kept,
    retained t xs g.part p.chain.base.claim.quantity,a.retained)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem sameTime : parts linked ⟨2,0⟩ = .ok (100,0,420,420,420,400,400,400) := by rfl
theorem later : parts linked ⟨4,0⟩ = .ok (100,0,420,420,420,360,360,360) := by rfl
theorem ambiguous : parts unlinked ⟨4,0⟩ = .error .chronology := by rfl
theorem resale : parts transferred ⟨4,0⟩ = .ok (200,0,400,400,400,250,250,250) := by rfl
theorem confusion : parts returned ⟨4,0⟩ = .ok (200,0,0,0,0,250,250,250) := by rfl

end Obligations.Audit.ChainSlicesTests
