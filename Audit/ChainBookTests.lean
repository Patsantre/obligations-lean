import Audit.ChainBook
import Audit.ChainSlicesTests
import Audit.SingleBookTests

namespace Obligations.Audit.ChainBookTests
open ClaimTransfer ChainSlicesTests SingleBalanceTests SingleBookTests

def last : NextTransfer String String :=
  ⟨{id := "третий",move := ⟨"право","Д","Ф","Р",⟨3,0⟩⟩,route := .agreement true true},none⟩

def repeated := {linked with chain := {linked.chain with
  subsequent := [last] ++ linked.chain.subsequent ++ [last]}}

def noLaterCash := {repeated with chain := {repeated.chain with
  base := {repeated.chain.base with payments := [early]}}}

def postponed := {rejected with chain := {rejected.chain with
  subsequent := [{last with proposal := {last.proposal with move := ⟨"право","Д","Т","Р",⟨5,0⟩⟩}}]}}

def orphan := {repeated with chain := {repeated.chain with
  immediateLinks := ("нет","третий") :: linked.chain.immediateLinks}}

def clash := {repeated with chain := {repeated.chain with subsequent :=
  {last with proposal := {last.proposal with move := ⟨"право","Д","Ф","Э",⟨3,0⟩⟩}} :: repeated.chain.subsequent}}

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem repeatedId : parts repeated ⟨4,0⟩ = .ok (100,0,420,420,420,360,360,360) := by rfl
theorem noLater : parts noLaterCash ⟨4,0⟩ = .ok (100,0,500,500,500,400,400,400) := by rfl
theorem priorOnly : check postponed ⟨4,0⟩ = .ok (175,0,825,825,175,175) := by rfl
theorem disconnected : parts orphan ⟨4,0⟩ = .error .chronology := by rfl
theorem conflict : parts clash ⟨4,0⟩ = .error .conflict := by rfl

end Obligations.Audit.ChainBookTests
