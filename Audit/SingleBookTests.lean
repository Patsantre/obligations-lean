import Audit.SingleBook
import Audit.SingleBalanceTests
import Audit.BookGrowth

namespace Obligations.Audit.SingleBookTests
open ClaimTransfer MixedPriceTests SingleBalanceTests BookGrowth

def rejected := {price with chain := {price.chain with base := {price.chain.base with
  proposal := {price.chain.base.proposal with route := .agreement true false}
  payments := [early,⟨"право","после",⟨3,0⟩,.pay ⟨"Д","К",(),75,false⟩⟩]}}}

def empty := {price with chain := {price.chain with base := {price.chain.base with payments := []}}}

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem pending : check rejected ⟨1,1⟩ = .ok (100,0,900,900,100,100) := by rfl
theorem failed : check rejected ⟨2,0⟩ = .ok (100,0,900,900,100,100) := by rfl
theorem paid : check rejected ⟨4,0⟩ = .ok (175,0,825,825,175,175) := by rfl
theorem none : check empty ⟨4,0⟩ = .ok (0,0,1000,1000,0,0) := by rfl
theorem overlap : added 10 [⟨0,4⟩] [⟨0,4⟩,⟨2,6⟩,⟨2,6⟩] = 2 := by rfl
theorem duplicate : added 10 [⟨0,4⟩] [⟨0,4⟩,⟨0,4⟩] = 0 := by rfl

end Obligations.Audit.SingleBookTests
