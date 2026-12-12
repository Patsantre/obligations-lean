import Audit.RedressShared
import Audit.OwnTests

namespace Obligations.Audit.RedressTests
open IndependentGuarantee Variation GuarantorLiability PacketCoverTests CapitalLedgerTests
open RedressShared OwnTests

def proc : GuaranteeResponse.Proceedings String String := ⟨"Г","Т",[],none,[]⟩
def rates : Interest := {calendar := fun _ => ⟨.common,none,some 3650,none⟩}
def facts : Evidence String String := {
  guarantee := "Г", demand := "Т", cash := "RUB", conduct := .absenceOfIntentProved
  losses := [("убыток",⟨.otherBankBreach,⟨24,8⟩,⟨25,1⟩,"покупатель",some true,some 100⟩)]
  redress := [("П",firstCost.2.receipt),("внешний",⟨"Г","Т","покупатель","RUB",⟨25,8⟩,7,some true⟩)]
  reservedForOthers := some 5}

def outsider : OwnAccount.Entry String String :=
  ("третье лицо",⟨"иной",⟨"Г","Т","покупатель","RUB",⟨25,7⟩,13,some true⟩⟩)

def book := {account with settlements := outsider :: account.settlements}
def mandateAll := {mandateTwo with cover := book}
def evaluate (f : File String String) (e := facts) := assess f proc (e.withCoverPayments book) rates seen
def capped := {two with original := {two.original with liabilityLimit := .additional 115}}

def award (n : Nat) : Award String String :=
  ⟨none,0,0,0,100,n,45,Money.paymentDuty "банк" "покупатель"
    (Transfer.mk (.money "RUB")) (n-45)⟩

theorem computed : evaluate two = .ok (award 100) ∧ evaluate capped = .ok (award 70) ∧
    two.recoveryTrace mandateAll seen true = .ok output ∧
    capped.recovery mandateAll seen = .ok output.result := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem combined :
    ∃ xs es rs lim spent above,
      Shared seen two proc facts mandateAll (award 100) output xs es rs lim spent above ∧
      ReturnCapacity.sum (rest output.state proc.demand seen) es =
        ReturnCapacity.sum (third output.state proc.demand seen) es +
        ReturnCapacity.sum (onlyExternal es (RedressPostings.here output.state proc.demand seen)) xs + 20 := by
  obtain ⟨xs,es,rs,lim,u,x,h⟩ :=
    joint seen two proc facts mandateAll rates (award 100) output computed.1 computed.2.2.1
  refine ⟨xs,es,rs,lim,u,x,h,?_⟩
  have bal := h.allocation
  have amt := h.expense
  change 45 = _ at bal
  change 65 = _ at amt
  omega

theorem limited :
    ∃ tr, output.result = tr.result ∧ ∃ xs es rs lim spent above,
      Shared seen capped proc facts mandateAll (award 70) tr xs es rs lim spent above :=
  public_result seen capped proc facts mandateAll rates (award 70) output.result
    computed.2.1 computed.2.2.2

def costs := [firstCost,secondCost,outsider]
def returns := [RedressRecords.receipt outsider,RedressRecords.receipt firstCost,
  RedressRecords.receipt secondCost,("внешний",⟨"Г","Т","покупатель","RUB",⟨25,8⟩,7,some true⟩)]

example :
    ReturnCapacity.sum (bank output.state "Т" seen) costs = 25 ∧
    ReturnCapacity.sum (third output.state "Т" seen) costs = 13 ∧
    ReturnCapacity.sum (rest output.state "Т" seen) costs = 40 ∧
    ReturnCapacity.sum (onlyExternal costs (RedressPostings.here output.state "Т" seen)) returns = 7 :=
  ⟨rfl,rfl,rfl,rfl⟩

example : evaluate two {facts with redress := [("П",{firstCost.2.receipt with amount := 26})]} =
    .error .duplicate := by rfl
example : evaluate capped {facts with reservedForOthers := none} = .error .otherClaims := by rfl
example : evaluate capped {facts with conduct := .unresolved} = .error .limit := by rfl
example : evaluate capped {facts with conduct := .intentional} = .ok (award 100) := by rfl

def decision := Penalty.decideAmount ⟨.contract,30⟩ none {debtor := .business} none
def clause : PenaltyAward String String :=
  ⟨"Г","Т","RUB","банк","покупатель",⟨25,8⟩,26,decision.toOption.get (by rfl),.offset⟩

example :
    assess two proc ({facts with penalty := some clause}.withCoverPayments book)
      {rates with displacedByPenalty := true} seen =
      .ok {(award 130) with penalty := 30} := by rfl

end Obligations.Audit.RedressTests
