import Audit.OwnCopies
import Audit.OwnClosing
import Audit.CapitalDecisionTests

namespace Obligations.Audit.OwnTests
open IndependentGuarantee Variation Cover PacketCoverTests CapitalLedgerTests
open OwnAccount OwnBalance OwnClosing

def firstCost : Entry String String :=
  ("П",⟨"банк",⟨"Г","Т","покупатель","RUB",⟨25,3⟩,25,some true⟩⟩)
def secondCost : Entry String String :=
  ("Р",⟨"банк",⟨"Г","Б","покупатель","RUB",⟨25,4⟩,40,some true⟩⟩)
def refund : Back String := ("В3",⟨"П",⟨25,5⟩,20⟩)
def account : Account String String := {
  agreement := some ⟨"Г","поставщик","банк",⟨25,3⟩,{ownLiability := .upTo 10}⟩
  settlements := [firstCost,secondCost,firstCost]
  consents := [⟨"Г","банк","поставщик","П",⟨25,4⟩,15⟩,
    ⟨"Г","банк","поставщик","Р",⟨25,6⟩,20⟩,
    ⟨"Г","банк","поставщик","Р",⟨26,1⟩,100⟩,
    ⟨"Г","банк","иной","Р",⟨25,6⟩,40⟩]
  refunds := [refund,refund]}

def g := tr.state.initial
def request := {mandateTwo with cover := account}
def output := {tr with liability := ⟨65,35,20,20⟩}

theorem recovered : two.recovery request seen = .ok output.result := by rfl

theorem no_transfer :
    output.result.onPrincipal = some ⟨"поставщик","банк",.perform ⟨.money "RUB",20⟩⟩ ∧
    output.liability.allowed - output.liability.refunded = 15 ∧
    ∃ c xs ys, Report account g c seen xs ys output.liability ∧
      surplus account g seen xs ys = 5 := by
  have run : two.recoveryTrace request seen true = .ok output := by rfl
  obtain ⟨c,xs,ys,_,w⟩ := document seen two request output run
  have eq : 20 + 20 = 35 + surplus account g seen xs ys := w.conservation
  exact ⟨rfl,rfl,c,xs,ys,w,by omega⟩

example : account.liability g "RUB" ⟨25,3⟩ = .ok ⟨25,10,0,10⟩ := by rfl
example : account.liability g "RUB" ⟨25,5⟩ = .ok ⟨65,25,20,10⟩ := by rfl
example : account.liability g "RUB" ⟨26,1⟩ = .ok ⟨65,55,20,40⟩ := by rfl
example : two.performanceRecovery request seen = .ok tr.result := by rfl

def withBack (rs : List (Back String)) := {account with refunds := rs}
example : (withBack [refund,("В3",⟨"П",⟨25,5⟩,19⟩)]).liability g "RUB" seen =
    .error .conflictingRecord := by rfl
example : (withBack [refund,("В4",⟨"П",⟨25,5⟩,6⟩)]).liability g "RUB" seen =
    .error .refund := by rfl
example : (withBack [("В4",⟨"П",⟨25,2⟩,1⟩)]).liability g "RUB" seen = .error .refund := by rfl
example : (withBack [("В4",⟨"нет",⟨25,6⟩,1⟩)]).liability g "RUB" seen = .error .refund := by rfl
example : (withBack [refund,("В4",⟨"Р",⟨25,7⟩,20⟩)]).liability g "RUB" seen =
    .ok ⟨65,35,40,0⟩ := by rfl

def unknown := {account with
  settlements := [("П",⟨"банк",{firstCost.2.receipt with discharges := none}⟩)]
  refunds := []}

example : unknown.liability g "RUB" seen = .error .title := by rfl
example : {account with settlements := [firstCost,("П",secondCost.2)]}.liability g "RUB" seen =
    .error .conflictingRecord := by rfl

end Obligations.Audit.OwnTests
