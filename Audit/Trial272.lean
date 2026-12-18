import Audit.Trial272.Variation
import Audit.Trial272.Actors
import Audit.Trial272.Additional
import Audit.Trial272.Allocation
import Audit.Trial272.Assents
import Audit.Trial272.Autonomy
import Audit.Trial272.Backing
import Audit.Trial272.CanvasLoss
import Audit.Trial272.Ceilings
import Audit.Trial272.Charge
import Audit.Trial272.Claimants
import Audit.Trial272.Conduct
import Audit.Trial272.Costs
import Audit.Trial272.Currency
import Audit.Trial272.Demand
import Audit.Trial272.DepositAfter
import Audit.Trial272.DepositRoute
import Audit.Trial272.Discharge
import Audit.Trial272.Double
import Audit.Trial272.Earnest
import Audit.Trial272.Election
import Audit.Trial272.EndBook
import Audit.Trial272.Ending
import Audit.Trial272.Exchange
import Audit.Trial272.Expiry
import Audit.Trial272.ExportBan
import Audit.Trial272.Exposure
import Audit.Trial272.Fault
import Audit.Trial272.Formal
import Audit.Trial272.Fractions
import Audit.Trial272.Future
import Audit.Trial272.Hindrance
import Audit.Trial272.IndemnityCases
import Audit.Trial272.Insurance
import Audit.Trial272.Interest
import Audit.Trial272.Letters
import Audit.Trial272.Location
import Audit.Trial272.LossCurve
import Audit.Trial272.Machine
import Audit.Trial272.Maturity
import Audit.Trial272.Opportunity
import Audit.Trial272.Pairing
import Audit.Trial272.Payer
import Audit.Trial272.Penalties
import Audit.Trial272.Persons
import Audit.Trial272.Plea
import Audit.Trial272.PledgeMove
import Audit.Trial272.Portion
import Audit.Trial272.Present
import Audit.Trial272.Priority
import Audit.Trial272.Promise
import Audit.Trial272.ProofOfPayment
import Audit.Trial272.Ranks
import Audit.Trial272.Receipt
import Audit.Trial272.Recourse
import Audit.Trial272.Recover
import Audit.Trial272.Reduction
import Audit.Trial272.RemainingPart
import Audit.Trial272.Remission
import Audit.Trial272.Repair
import Audit.Trial272.RepairDebt
import Audit.Trial272.Replace
import Audit.Trial272.Reserve
import Audit.Trial272.Review
import Audit.Trial272.Revisions
import Audit.Trial272.Selection
import Audit.Trial272.Seller
import Audit.Trial272.Service
import Audit.Trial272.SharedFault
import Audit.Trial272.Subrogation
import Audit.Trial272.Succession
import Audit.Trial272.SuretyForm
import Audit.Trial272.SuretyScope
import Audit.Trial272.Suspension
import Audit.Trial272.Takeover
import Audit.Trial272.Terms
import Audit.Trial272.Title
import Audit.Trial272.Trading
import Audit.Trial272.Transfer
import Audit.Trial272.Veto
import Audit.Trial272.Waiver
import Audit.Trial272.Warning
import Audit.Trial272.WorkLoss
import Audit.Trial272.Posting
import Audit.Trial272.ExpensePriority
import Audit.Trial272.SaleLedger
import Audit.Trial272.Correspondence
import Audit.Trial272.Moments
import Audit.Trial272.Fit
import Audit.Trial272.Linked

/-!
Сертификат включает совместимость и содержательную чувствительность для каждого кода.
Квантор ограничен перечисленными допустимыми историями соответствующего дела.
Список кодов соответствует позициям контрольной точки 603bb85 в исходном порядке.
-/
namespace Obligations.Audit.Trial272
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

theorem Conduct.P001.sensitive : Conduct.P001.trial.Sensitive :=
  Conduct.P001.trial.change Conduct.P001.checked 0 1 rfl
def Conduct.P001.intervention : Trial.Variant := ⟨0,[[1,0]]⟩
theorem Conduct.P001.intervention_rejected : Conduct.P001.trial.Disagrees Conduct.P001.intervention :=
  Conduct.P001.trial.reject Conduct.P001.checked Conduct.P001.intervention rfl
def Conduct.P001.ruleChange : Trial.Variant := ⟨0,[[1,0]]⟩
theorem Conduct.P001.ruleChange_rejected : Conduct.P001.trial.Disagrees Conduct.P001.ruleChange :=
  Conduct.P001.trial.reject Conduct.P001.checked Conduct.P001.ruleChange rfl

theorem Conduct.P002.sensitive : Conduct.P002.trial.Sensitive :=
  Conduct.P002.trial.change Conduct.P002.checked 0 3 rfl
def Conduct.P002.intervention : Trial.Variant := ⟨1,[[0,0,0]]⟩
theorem Conduct.P002.intervention_rejected : Conduct.P002.trial.Disagrees Conduct.P002.intervention :=
  Conduct.P002.trial.reject Conduct.P002.checked Conduct.P002.intervention rfl
def Conduct.P002.ruleChange : Trial.Variant := ⟨4,[[30,8,10]]⟩
theorem Conduct.P002.ruleChange_rejected : Conduct.P002.trial.Disagrees Conduct.P002.ruleChange :=
  Conduct.P002.trial.reject Conduct.P002.checked Conduct.P002.ruleChange rfl

theorem Conduct.P003.sensitive : Conduct.P003.trial.Sensitive :=
  Conduct.P003.trial.change Conduct.P003.checked 0 1 rfl
def Conduct.P003.intervention : Trial.Variant := ⟨3,[[0,10,0]]⟩
theorem Conduct.P003.intervention_rejected : Conduct.P003.trial.Disagrees Conduct.P003.intervention :=
  Conduct.P003.trial.reject Conduct.P003.checked Conduct.P003.intervention rfl
def Conduct.P003.ruleChange : Trial.Variant := ⟨8,[[1,0,2]]⟩
theorem Conduct.P003.ruleChange_rejected : Conduct.P003.trial.Disagrees Conduct.P003.ruleChange :=
  Conduct.P003.trial.reject Conduct.P003.checked Conduct.P003.ruleChange rfl

theorem Priority.P004.sensitive : Priority.P004.trial.Sensitive :=
  Priority.P004.trial.change Priority.P004.checked 0 1 rfl
def Priority.P004.intervention : Trial.Variant := ⟨4,[[2,8,0]]⟩
theorem Priority.P004.intervention_rejected : Priority.P004.trial.Disagrees Priority.P004.intervention :=
  Priority.P004.trial.reject Priority.P004.checked Priority.P004.intervention rfl
def Priority.P004.ruleChange : Trial.Variant := ⟨3,[[2,8,0]]⟩
theorem Priority.P004.ruleChange_rejected : Priority.P004.trial.Disagrees Priority.P004.ruleChange :=
  Priority.P004.trial.reject Priority.P004.checked Priority.P004.ruleChange rfl

theorem Priority.P005.sensitive : Priority.P005.trial.Sensitive :=
  Priority.P005.trial.change Priority.P005.checked 0 1 rfl
def Priority.P005.intervention : Trial.Variant := ⟨2,[[1,1,0,0]]⟩
theorem Priority.P005.intervention_rejected : Priority.P005.trial.Disagrees Priority.P005.intervention :=
  Priority.P005.trial.reject Priority.P005.checked Priority.P005.intervention rfl
def Priority.P005.ruleChange : Trial.Variant := ⟨1,[[1,1,0,0]]⟩
theorem Priority.P005.ruleChange_rejected : Priority.P005.trial.Disagrees Priority.P005.ruleChange :=
  Priority.P005.trial.reject Priority.P005.checked Priority.P005.ruleChange rfl

theorem Priority.P006.sensitive : Priority.P006.trial.Sensitive :=
  Priority.P006.trial.change Priority.P006.checked 0 1 rfl
def Priority.P006.intervention : Trial.Variant := ⟨2,[[1,1,0]]⟩
theorem Priority.P006.intervention_rejected : Priority.P006.trial.Disagrees Priority.P006.intervention :=
  Priority.P006.trial.reject Priority.P006.checked Priority.P006.intervention rfl
def Priority.P006.ruleChange : Trial.Variant := ⟨3,[[1,1,0]]⟩
theorem Priority.P006.ruleChange_rejected : Priority.P006.trial.Disagrees Priority.P006.ruleChange :=
  Priority.P006.trial.reject Priority.P006.checked Priority.P006.ruleChange rfl

theorem Persons.P007.sensitive : Persons.P007.trial.Sensitive :=
  Persons.P007.trial.change Persons.P007.checked 0 1 rfl
def Persons.P007.intervention : Trial.Variant := ⟨2,[[20,0,1,60],[30,0,1,60]]⟩
theorem Persons.P007.intervention_rejected : Persons.P007.trial.Disagrees Persons.P007.intervention :=
  Persons.P007.trial.reject Persons.P007.checked Persons.P007.intervention rfl
def Persons.P007.ruleChange : Trial.Variant := ⟨1,[[20,1,1,60]]⟩
theorem Persons.P007.ruleChange_rejected : Persons.P007.trial.Disagrees Persons.P007.ruleChange :=
  Persons.P007.trial.reject Persons.P007.checked Persons.P007.ruleChange rfl

theorem Persons.P008.sensitive : Persons.P008.trial.Sensitive :=
  Persons.P008.trial.change Persons.P008.checked 2 3 rfl
def Persons.P008.intervention : Trial.Variant := ⟨3,[[1,10,20,7]]⟩
theorem Persons.P008.intervention_rejected : Persons.P008.trial.Disagrees Persons.P008.intervention :=
  Persons.P008.trial.reject Persons.P008.checked Persons.P008.intervention rfl
def Persons.P008.ruleChange : Trial.Variant := ⟨4,[[0,10,20,0]]⟩
theorem Persons.P008.ruleChange_rejected : Persons.P008.trial.Disagrees Persons.P008.ruleChange :=
  Persons.P008.trial.reject Persons.P008.checked Persons.P008.ruleChange rfl

theorem Persons.P009.sensitive : Persons.P009.trial.Sensitive :=
  Persons.P009.trial.change Persons.P009.checked 0 1 rfl
def Persons.P009.intervention : Trial.Variant := ⟨0,[[0,0,1]]⟩
theorem Persons.P009.intervention_rejected : Persons.P009.trial.Disagrees Persons.P009.intervention :=
  Persons.P009.trial.reject Persons.P009.checked Persons.P009.intervention rfl
def Persons.P009.ruleChange : Trial.Variant := ⟨0,[[0,0,0]]⟩
theorem Persons.P009.ruleChange_rejected : Persons.P009.trial.Disagrees Persons.P009.ruleChange :=
  Persons.P009.trial.reject Persons.P009.checked Persons.P009.ruleChange rfl

theorem Election.P010.sensitive : Election.P010.trial.Sensitive :=
  Election.P010.trial.change Election.P010.checked 0 1 rfl
def Election.P010.intervention : Trial.Variant := ⟨2,[[1,15,0]]⟩
theorem Election.P010.intervention_rejected : Election.P010.trial.Disagrees Election.P010.intervention :=
  Election.P010.trial.reject Election.P010.checked Election.P010.intervention rfl
def Election.P010.ruleChange : Trial.Variant := ⟨0,[[4,0,1]]⟩
theorem Election.P010.ruleChange_rejected : Election.P010.trial.Disagrees Election.P010.ruleChange :=
  Election.P010.trial.reject Election.P010.checked Election.P010.ruleChange rfl

theorem Election.P011.sensitive : Election.P011.trial.Sensitive :=
  Election.P011.trial.change Election.P011.checked 0 1 rfl
def Election.P011.intervention : Trial.Variant := ⟨0,[[2,0,1]]⟩
theorem Election.P011.intervention_rejected : Election.P011.trial.Disagrees Election.P011.intervention :=
  Election.P011.trial.reject Election.P011.checked Election.P011.intervention rfl
def Election.P011.ruleChange : Trial.Variant := ⟨2,[[3,22,0]]⟩
theorem Election.P011.ruleChange_rejected : Election.P011.trial.Disagrees Election.P011.ruleChange :=
  Election.P011.trial.reject Election.P011.checked Election.P011.ruleChange rfl

theorem Election.P012.sensitive : Election.P012.trial.Sensitive :=
  Election.P012.trial.change Election.P012.checked 0 2 rfl
def Election.P012.intervention : Trial.Variant := ⟨0,[[1,1,22,8]]⟩
theorem Election.P012.intervention_rejected : Election.P012.trial.Disagrees Election.P012.intervention :=
  Election.P012.trial.reject Election.P012.checked Election.P012.intervention rfl
def Election.P012.ruleChange : Trial.Variant := ⟨2,[[0,1,22,8]]⟩
theorem Election.P012.ruleChange_rejected : Election.P012.trial.Disagrees Election.P012.ruleChange :=
  Election.P012.trial.reject Election.P012.checked Election.P012.ruleChange rfl

theorem Repair.P013.sensitive : Repair.P013.trial.Sensitive :=
  Repair.P013.trial.change Repair.P013.checked 2 5 rfl
def Repair.P013.intervention : Trial.Variant := ⟨0,[[1,1,3]]⟩
theorem Repair.P013.intervention_rejected : Repair.P013.trial.Disagrees Repair.P013.intervention :=
  Repair.P013.trial.reject Repair.P013.checked Repair.P013.intervention rfl
def Repair.P013.ruleChange : Trial.Variant := ⟨0,[[1,1,3]]⟩
theorem Repair.P013.ruleChange_rejected : Repair.P013.trial.Disagrees Repair.P013.ruleChange :=
  Repair.P013.trial.reject Repair.P013.checked Repair.P013.ruleChange rfl

theorem Repair.P014.sensitive : Repair.P014.trial.Sensitive :=
  Repair.P014.trial.change Repair.P014.checked 0 1 rfl
def Repair.P014.intervention : Trial.Variant := ⟨0,[[0,14,8,4,16]]⟩
theorem Repair.P014.intervention_rejected : Repair.P014.trial.Disagrees Repair.P014.intervention :=
  Repair.P014.trial.reject Repair.P014.checked Repair.P014.intervention rfl
def Repair.P014.ruleChange : Trial.Variant := ⟨4,[[3,11,5,4,13]]⟩
theorem Repair.P014.ruleChange_rejected : Repair.P014.trial.Disagrees Repair.P014.ruleChange :=
  Repair.P014.trial.reject Repair.P014.checked Repair.P014.ruleChange rfl

theorem Ranks.P015.sensitive : Ranks.P015.trial.Sensitive :=
  Ranks.P015.trial.change Ranks.P015.checked 0 1 rfl
def Ranks.P015.intervention : Trial.Variant := ⟨0,[[0,1,0,0]]⟩
theorem Ranks.P015.intervention_rejected : Ranks.P015.trial.Disagrees Ranks.P015.intervention :=
  Ranks.P015.trial.reject Ranks.P015.checked Ranks.P015.intervention rfl
def Ranks.P015.ruleChange : Trial.Variant := ⟨0,[[0,1,0,1]]⟩
theorem Ranks.P015.ruleChange_rejected : Ranks.P015.trial.Disagrees Ranks.P015.ruleChange :=
  Ranks.P015.trial.reject Ranks.P015.checked Ranks.P015.ruleChange rfl

theorem Ranks.P016.sensitive : Ranks.P016.trial.Sensitive :=
  Ranks.P016.trial.change Ranks.P016.checked 0 1 rfl
def Ranks.P016.intervention : Trial.Variant := ⟨1,[[1,0,13,14]]⟩
theorem Ranks.P016.intervention_rejected : Ranks.P016.trial.Disagrees Ranks.P016.intervention :=
  Ranks.P016.trial.reject Ranks.P016.checked Ranks.P016.intervention rfl
def Ranks.P016.ruleChange : Trial.Variant := ⟨0,[[1,0,14,25]]⟩
theorem Ranks.P016.ruleChange_rejected : Ranks.P016.trial.Disagrees Ranks.P016.ruleChange :=
  Ranks.P016.trial.reject Ranks.P016.checked Ranks.P016.ruleChange rfl

theorem Ranks.P017.sensitive : Ranks.P017.trial.Sensitive :=
  Ranks.P017.trial.change Ranks.P017.checked 0 1 rfl
def Ranks.P017.intervention : Trial.Variant := ⟨0,[[19,54,14,73]]⟩
theorem Ranks.P017.intervention_rejected : Ranks.P017.trial.Disagrees Ranks.P017.intervention :=
  Ranks.P017.trial.reject Ranks.P017.checked Ranks.P017.intervention rfl
def Ranks.P017.ruleChange : Trial.Variant := ⟨0,[[19,54,14,73]]⟩
theorem Ranks.P017.ruleChange_rejected : Ranks.P017.trial.Disagrees Ranks.P017.ruleChange :=
  Ranks.P017.trial.reject Ranks.P017.checked Ranks.P017.ruleChange rfl

theorem Ranks.P018.sensitive : Ranks.P018.trial.Sensitive :=
  Ranks.P018.trial.change Ranks.P018.checked 0 1 rfl
def Ranks.P018.intervention : Trial.Variant := ⟨0,[[1,1,1]]⟩
theorem Ranks.P018.intervention_rejected : Ranks.P018.trial.Disagrees Ranks.P018.intervention :=
  Ranks.P018.trial.reject Ranks.P018.checked Ranks.P018.intervention rfl
def Ranks.P018.ruleChange : Trial.Variant := ⟨0,[[0,0,0]]⟩
theorem Ranks.P018.ruleChange_rejected : Ranks.P018.trial.Disagrees Ranks.P018.ruleChange :=
  Ranks.P018.trial.reject Ranks.P018.checked Ranks.P018.ruleChange rfl

theorem Costs.P019.sensitive : Costs.P019.trial.Sensitive :=
  Costs.P019.trial.change Costs.P019.checked 0 1 rfl
def Costs.P019.intervention : Trial.Variant := ⟨0,[[0,0,20,0,12]]⟩
theorem Costs.P019.intervention_rejected : Costs.P019.trial.Disagrees Costs.P019.intervention :=
  Costs.P019.trial.reject Costs.P019.checked Costs.P019.intervention rfl
def Costs.P019.ruleChange : Trial.Variant := ⟨1,[[0,1,10,12,0]]⟩
theorem Costs.P019.ruleChange_rejected : Costs.P019.trial.Disagrees Costs.P019.ruleChange :=
  Costs.P019.trial.reject Costs.P019.checked Costs.P019.ruleChange rfl

theorem Terms.P020.sensitive : Terms.P020.trial.Sensitive :=
  Terms.P020.trial.change Terms.P020.checked 1 3 rfl
def Terms.P020.intervention : Trial.Variant := ⟨2,[[3,7,1]]⟩
theorem Terms.P020.intervention_rejected : Terms.P020.trial.Disagrees Terms.P020.intervention :=
  Terms.P020.trial.reject Terms.P020.checked Terms.P020.intervention rfl
def Terms.P020.ruleChange : Trial.Variant := ⟨2,[[0,0,0]]⟩
theorem Terms.P020.ruleChange_rejected : Terms.P020.trial.Disagrees Terms.P020.ruleChange :=
  Terms.P020.trial.reject Terms.P020.checked Terms.P020.ruleChange rfl

theorem Terms.P021.sensitive : Terms.P021.trial.Sensitive :=
  Terms.P021.trial.change Terms.P021.checked 1 2 rfl
def Terms.P021.intervention : Trial.Variant := ⟨2,[[3,7,1]]⟩
theorem Terms.P021.intervention_rejected : Terms.P021.trial.Disagrees Terms.P021.intervention :=
  Terms.P021.trial.reject Terms.P021.checked Terms.P021.intervention rfl
def Terms.P021.ruleChange : Trial.Variant := ⟨0,[[0,0,0],[3,7,1]]⟩
theorem Terms.P021.ruleChange_rejected : Terms.P021.trial.Disagrees Terms.P021.ruleChange :=
  Terms.P021.trial.reject Terms.P021.checked Terms.P021.ruleChange rfl

theorem Terms.P022.sensitive : Terms.P022.trial.Sensitive :=
  Terms.P022.trial.change Terms.P022.checked 0 2 rfl
def Terms.P022.intervention : Trial.Variant := ⟨1,[[30,10,20,0,0]]⟩
theorem Terms.P022.intervention_rejected : Terms.P022.trial.Disagrees Terms.P022.intervention :=
  Terms.P022.trial.reject Terms.P022.checked Terms.P022.intervention rfl
def Terms.P022.ruleChange : Trial.Variant := ⟨0,[[0,0,0,10,0]]⟩
theorem Terms.P022.ruleChange_rejected : Terms.P022.trial.Disagrees Terms.P022.ruleChange :=
  Terms.P022.trial.reject Terms.P022.checked Terms.P022.ruleChange rfl

theorem Terms.P023.sensitive : Terms.P023.trial.Sensitive :=
  Terms.P023.trial.change Terms.P023.checked 0 1 rfl
def Terms.P023.intervention : Trial.Variant := ⟨2,[[2,2,1,40]]⟩
theorem Terms.P023.intervention_rejected : Terms.P023.trial.Disagrees Terms.P023.intervention :=
  Terms.P023.trial.reject Terms.P023.checked Terms.P023.intervention rfl
def Terms.P023.ruleChange : Trial.Variant := ⟨1,[[2,2,1,40]]⟩
theorem Terms.P023.ruleChange_rejected : Terms.P023.trial.Disagrees Terms.P023.ruleChange :=
  Terms.P023.trial.reject Terms.P023.checked Terms.P023.ruleChange rfl

theorem Receipt.P024.sensitive : Receipt.P024.trial.Sensitive :=
  Receipt.P024.trial.change Receipt.P024.checked 2 3 rfl
def Receipt.P024.intervention : Trial.Variant := ⟨1,[[100,0,60,1]]⟩
theorem Receipt.P024.intervention_rejected : Receipt.P024.trial.Disagrees Receipt.P024.intervention :=
  Receipt.P024.trial.reject Receipt.P024.checked Receipt.P024.intervention rfl
def Receipt.P024.ruleChange : Trial.Variant := ⟨3,[[0,100,60,0]]⟩
theorem Receipt.P024.ruleChange_rejected : Receipt.P024.trial.Disagrees Receipt.P024.ruleChange :=
  Receipt.P024.trial.reject Receipt.P024.checked Receipt.P024.ruleChange rfl

theorem Receipt.P025.sensitive : Receipt.P025.trial.Sensitive :=
  Receipt.P025.trial.change Receipt.P025.checked 1 2 rfl
def Receipt.P025.intervention : Trial.Variant := ⟨5,[[1,1,1]]⟩
theorem Receipt.P025.intervention_rejected : Receipt.P025.trial.Disagrees Receipt.P025.intervention :=
  Receipt.P025.trial.reject Receipt.P025.checked Receipt.P025.intervention rfl
def Receipt.P025.ruleChange : Trial.Variant := ⟨5,[[1,1,1]]⟩
theorem Receipt.P025.ruleChange_rejected : Receipt.P025.trial.Disagrees Receipt.P025.ruleChange :=
  Receipt.P025.trial.reject Receipt.P025.checked Receipt.P025.ruleChange rfl

theorem Payer.P026.sensitive : Payer.P026.trial.Sensitive :=
  Payer.P026.trial.change Payer.P026.checked 0 1 rfl
def Payer.P026.intervention : Trial.Variant := ⟨2,[[0,0,0]]⟩
theorem Payer.P026.intervention_rejected : Payer.P026.trial.Disagrees Payer.P026.intervention :=
  Payer.P026.trial.reject Payer.P026.checked Payer.P026.intervention rfl
def Payer.P026.ruleChange : Trial.Variant := ⟨0,[[0,0,0]]⟩
theorem Payer.P026.ruleChange_rejected : Payer.P026.trial.Disagrees Payer.P026.ruleChange :=
  Payer.P026.trial.reject Payer.P026.checked Payer.P026.ruleChange rfl

theorem Payer.P027.sensitive : Payer.P027.trial.Sensitive :=
  Payer.P027.trial.change Payer.P027.checked 0 2 rfl
def Payer.P027.intervention : Trial.Variant := ⟨0,[[0,0,0]]⟩
theorem Payer.P027.intervention_rejected : Payer.P027.trial.Disagrees Payer.P027.intervention :=
  Payer.P027.trial.reject Payer.P027.checked Payer.P027.intervention rfl
def Payer.P027.ruleChange : Trial.Variant := ⟨2,[[0,0,0]]⟩
theorem Payer.P027.ruleChange_rejected : Payer.P027.trial.Disagrees Payer.P027.ruleChange :=
  Payer.P027.trial.reject Payer.P027.checked Payer.P027.ruleChange rfl

theorem Payer.P028.sensitive : Payer.P028.trial.Sensitive :=
  Payer.P028.trial.change Payer.P028.checked 0 1 rfl
def Payer.P028.intervention : Trial.Variant := ⟨0,[[1,1,1]]⟩
theorem Payer.P028.intervention_rejected : Payer.P028.trial.Disagrees Payer.P028.intervention :=
  Payer.P028.trial.reject Payer.P028.checked Payer.P028.intervention rfl
def Payer.P028.ruleChange : Trial.Variant := ⟨0,[[1,1,1]]⟩
theorem Payer.P028.ruleChange_rejected : Payer.P028.trial.Disagrees Payer.P028.ruleChange :=
  Payer.P028.trial.reject Payer.P028.checked Payer.P028.ruleChange rfl

theorem Payer.P029.sensitive : Payer.P029.trial.Sensitive :=
  Payer.P029.trial.change Payer.P029.checked 0 2 rfl
def Payer.P029.intervention : Trial.Variant := ⟨3,[[10,80,20,0,80]]⟩
theorem Payer.P029.intervention_rejected : Payer.P029.trial.Disagrees Payer.P029.intervention :=
  Payer.P029.trial.reject Payer.P029.checked Payer.P029.intervention rfl
def Payer.P029.ruleChange : Trial.Variant := ⟨3,[[10,80,20,0,80]]⟩
theorem Payer.P029.ruleChange_rejected : Payer.P029.trial.Disagrees Payer.P029.ruleChange :=
  Payer.P029.trial.reject Payer.P029.checked Payer.P029.ruleChange rfl

theorem Payer.P030.sensitive : Payer.P030.trial.Sensitive :=
  Payer.P030.trial.change Payer.P030.checked 0 3 rfl
def Payer.P030.intervention : Trial.Variant := ⟨1,[[25,25,10,29,0]]⟩
theorem Payer.P030.intervention_rejected : Payer.P030.trial.Disagrees Payer.P030.intervention :=
  Payer.P030.trial.reject Payer.P030.checked Payer.P030.intervention rfl
def Payer.P030.ruleChange : Trial.Variant := ⟨0,[[50,25,10,29,0]]⟩
theorem Payer.P030.ruleChange_rejected : Payer.P030.trial.Disagrees Payer.P030.ruleChange :=
  Payer.P030.trial.reject Payer.P030.checked Payer.P030.ruleChange rfl

theorem Payer.P031.sensitive : Payer.P031.trial.Sensitive :=
  Payer.P031.trial.change Payer.P031.checked 0 3 rfl
def Payer.P031.intervention : Trial.Variant := ⟨1,[[30,10,2]]⟩
theorem Payer.P031.intervention_rejected : Payer.P031.trial.Disagrees Payer.P031.intervention :=
  Payer.P031.trial.reject Payer.P031.checked Payer.P031.intervention rfl
def Payer.P031.ruleChange : Trial.Variant := ⟨5,[[30,10,2]]⟩
theorem Payer.P031.ruleChange_rejected : Payer.P031.trial.Disagrees Payer.P031.ruleChange :=
  Payer.P031.trial.reject Payer.P031.checked Payer.P031.ruleChange rfl

theorem Maturity.P032.sensitive : Maturity.P032.trial.Sensitive :=
  Maturity.P032.trial.change Maturity.P032.checked 0 1 rfl
def Maturity.P032.intervention : Trial.Variant := ⟨0,[[10,7,13,3]]⟩
theorem Maturity.P032.intervention_rejected : Maturity.P032.trial.Disagrees Maturity.P032.intervention :=
  Maturity.P032.trial.reject Maturity.P032.checked Maturity.P032.intervention rfl
def Maturity.P032.ruleChange : Trial.Variant := ⟨0,[[10,4,10,6]]⟩
theorem Maturity.P032.ruleChange_rejected : Maturity.P032.trial.Disagrees Maturity.P032.ruleChange :=
  Maturity.P032.trial.reject Maturity.P032.checked Maturity.P032.ruleChange rfl

theorem Maturity.P033.sensitive : Maturity.P033.trial.Sensitive :=
  Maturity.P033.trial.change Maturity.P033.checked 0 1 rfl
def Maturity.P033.intervention : Trial.Variant := ⟨0,[[5,5,0]]⟩
theorem Maturity.P033.intervention_rejected : Maturity.P033.trial.Disagrees Maturity.P033.intervention :=
  Maturity.P033.trial.reject Maturity.P033.checked Maturity.P033.intervention rfl
def Maturity.P033.ruleChange : Trial.Variant := ⟨0,[[5,12,0]]⟩
theorem Maturity.P033.ruleChange_rejected : Maturity.P033.trial.Disagrees Maturity.P033.ruleChange :=
  Maturity.P033.trial.reject Maturity.P033.checked Maturity.P033.ruleChange rfl

theorem Maturity.P034.sensitive : Maturity.P034.trial.Sensitive :=
  Maturity.P034.trial.change Maturity.P034.checked 0 1 rfl
def Maturity.P034.intervention : Trial.Variant := ⟨0,[[0,0,0,100,60]]⟩
theorem Maturity.P034.intervention_rejected : Maturity.P034.trial.Disagrees Maturity.P034.intervention :=
  Maturity.P034.trial.reject Maturity.P034.checked Maturity.P034.intervention rfl
def Maturity.P034.ruleChange : Trial.Variant := ⟨6,[[0,4,60,40,0]]⟩
theorem Maturity.P034.ruleChange_rejected : Maturity.P034.trial.Disagrees Maturity.P034.ruleChange :=
  Maturity.P034.trial.reject Maturity.P034.checked Maturity.P034.ruleChange rfl

theorem Location.P035.sensitive : Location.P035.trial.Sensitive :=
  Location.P035.trial.change Location.P035.checked 0 1 rfl
def Location.P035.intervention : Trial.Variant := ⟨1,[[31,1,0]]⟩
theorem Location.P035.intervention_rejected : Location.P035.trial.Disagrees Location.P035.intervention :=
  Location.P035.trial.reject Location.P035.checked Location.P035.intervention rfl
def Location.P035.ruleChange : Trial.Variant := ⟨0,[[21,0,0]]⟩
theorem Location.P035.ruleChange_rejected : Location.P035.trial.Disagrees Location.P035.ruleChange :=
  Location.P035.trial.reject Location.P035.checked Location.P035.ruleChange rfl

theorem Location.P036.sensitive : Location.P036.trial.Sensitive :=
  Location.P036.trial.change Location.P036.checked 0 1 rfl
def Location.P036.intervention : Trial.Variant := ⟨0,[[11,0,1]]⟩
theorem Location.P036.intervention_rejected : Location.P036.trial.Disagrees Location.P036.intervention :=
  Location.P036.trial.reject Location.P036.checked Location.P036.intervention rfl
def Location.P036.ruleChange : Trial.Variant := ⟨0,[[21,0,1]]⟩
theorem Location.P036.ruleChange_rejected : Location.P036.trial.Disagrees Location.P036.ruleChange :=
  Location.P036.trial.reject Location.P036.checked Location.P036.ruleChange rfl

theorem Location.P037.sensitive : Location.P037.trial.Sensitive :=
  Location.P037.trial.change Location.P037.checked 0 1 rfl
def Location.P037.intervention : Trial.Variant := ⟨0,[[31,0,1]]⟩
theorem Location.P037.intervention_rejected : Location.P037.trial.Disagrees Location.P037.intervention :=
  Location.P037.trial.reject Location.P037.checked Location.P037.intervention rfl
def Location.P037.ruleChange : Trial.Variant := ⟨0,[[11,0,1]]⟩
theorem Location.P037.ruleChange_rejected : Location.P037.trial.Disagrees Location.P037.ruleChange :=
  Location.P037.trial.reject Location.P037.checked Location.P037.ruleChange rfl

theorem Location.P038.sensitive : Location.P038.trial.Sensitive :=
  Location.P038.trial.change Location.P038.checked 0 1 rfl
def Location.P038.intervention : Trial.Variant := ⟨1,[[31,1,0]]⟩
theorem Location.P038.intervention_rejected : Location.P038.trial.Disagrees Location.P038.intervention :=
  Location.P038.trial.reject Location.P038.checked Location.P038.intervention rfl
def Location.P038.ruleChange : Trial.Variant := ⟨0,[[11,0,1]]⟩
theorem Location.P038.ruleChange_rejected : Location.P038.trial.Disagrees Location.P038.ruleChange :=
  Location.P038.trial.reject Location.P038.checked Location.P038.ruleChange rfl

theorem Location.P039.sensitive : Location.P039.trial.Sensitive :=
  Location.P039.trial.change Location.P039.checked 0 1 rfl
def Location.P039.intervention : Trial.Variant := ⟨0,[[11,0,1]]⟩
theorem Location.P039.intervention_rejected : Location.P039.trial.Disagrees Location.P039.intervention :=
  Location.P039.trial.reject Location.P039.checked Location.P039.intervention rfl
def Location.P039.ruleChange : Trial.Variant := ⟨0,[[11,0,1]]⟩
theorem Location.P039.ruleChange_rejected : Location.P039.trial.Disagrees Location.P039.ruleChange :=
  Location.P039.trial.reject Location.P039.checked Location.P039.ruleChange rfl

theorem Location.P040.sensitive : Location.P040.trial.Sensitive :=
  Location.P040.trial.change Location.P040.checked 0 1 rfl
def Location.P040.intervention : Trial.Variant := ⟨0,[[21,0,1]]⟩
theorem Location.P040.intervention_rejected : Location.P040.trial.Disagrees Location.P040.intervention :=
  Location.P040.trial.reject Location.P040.checked Location.P040.intervention rfl
def Location.P040.ruleChange : Trial.Variant := ⟨0,[[11,0,1]]⟩
theorem Location.P040.ruleChange_rejected : Location.P040.trial.Disagrees Location.P040.ruleChange :=
  Location.P040.trial.reject Location.P040.checked Location.P040.ruleChange rfl

theorem Location.P041.sensitive : Location.P041.trial.Sensitive :=
  Location.P041.trial.change Location.P041.checked 0 1 rfl
def Location.P041.intervention : Trial.Variant := ⟨0,[[21,0,1]]⟩
theorem Location.P041.intervention_rejected : Location.P041.trial.Disagrees Location.P041.intervention :=
  Location.P041.trial.reject Location.P041.checked Location.P041.intervention rfl
def Location.P041.ruleChange : Trial.Variant := ⟨0,[[21,0,1]]⟩
theorem Location.P041.ruleChange_rejected : Location.P041.trial.Disagrees Location.P041.ruleChange :=
  Location.P041.trial.reject Location.P041.checked Location.P041.ruleChange rfl

theorem Location.P042.sensitive : Location.P042.trial.Sensitive :=
  Location.P042.trial.change Location.P042.checked 0 1 rfl
def Location.P042.intervention : Trial.Variant := ⟨0,[[31,9,0,10,10]]⟩
theorem Location.P042.intervention_rejected : Location.P042.trial.Disagrees Location.P042.intervention :=
  Location.P042.trial.reject Location.P042.checked Location.P042.intervention rfl
def Location.P042.ruleChange : Trial.Variant := ⟨1,[[31,9,0,10,20]]⟩
theorem Location.P042.ruleChange_rejected : Location.P042.trial.Disagrees Location.P042.ruleChange :=
  Location.P042.trial.reject Location.P042.checked Location.P042.ruleChange rfl

theorem Currency.P043.sensitive : Currency.P043.trial.Sensitive :=
  Currency.P043.trial.change Currency.P043.checked 0 1 rfl
def Currency.P043.intervention : Trial.Variant := ⟨0,[[1,1,140,10,20]]⟩
theorem Currency.P043.intervention_rejected : Currency.P043.trial.Disagrees Currency.P043.intervention :=
  Currency.P043.trial.reject Currency.P043.checked Currency.P043.intervention rfl
def Currency.P043.ruleChange : Trial.Variant := ⟨0,[[1,1,70,20,10]]⟩
theorem Currency.P043.ruleChange_rejected : Currency.P043.trial.Disagrees Currency.P043.ruleChange :=
  Currency.P043.trial.reject Currency.P043.checked Currency.P043.ruleChange rfl

theorem Currency.P044.sensitive : Currency.P044.trial.Sensitive :=
  Currency.P044.trial.change Currency.P044.checked 0 1 rfl
def Currency.P044.intervention : Trial.Variant := ⟨1,[[1,2,60,0]]⟩
theorem Currency.P044.intervention_rejected : Currency.P044.trial.Disagrees Currency.P044.intervention :=
  Currency.P044.trial.reject Currency.P044.checked Currency.P044.intervention rfl
def Currency.P044.ruleChange : Trial.Variant := ⟨4,[[1,3,90,0]]⟩
theorem Currency.P044.ruleChange_rejected : Currency.P044.trial.Disagrees Currency.P044.ruleChange :=
  Currency.P044.trial.reject Currency.P044.checked Currency.P044.ruleChange rfl

theorem Currency.P045.sensitive : Currency.P045.trial.Sensitive :=
  Currency.P045.trial.change Currency.P045.checked 0 1 rfl
def Currency.P045.intervention : Trial.Variant := ⟨1,[[1,2,30,10,20]]⟩
theorem Currency.P045.intervention_rejected : Currency.P045.trial.Disagrees Currency.P045.intervention :=
  Currency.P045.trial.reject Currency.P045.checked Currency.P045.intervention rfl
def Currency.P045.ruleChange : Trial.Variant := ⟨2,[[1,1,60,10,20]]⟩
theorem Currency.P045.ruleChange_rejected : Currency.P045.trial.Disagrees Currency.P045.ruleChange :=
  Currency.P045.trial.reject Currency.P045.checked Currency.P045.ruleChange rfl

theorem Service.P046.sensitive : Service.P046.trial.Sensitive :=
  Service.P046.trial.change Service.P046.checked 0 1 rfl
def Service.P046.intervention : Trial.Variant := ⟨4,[[1,20,1]]⟩
theorem Service.P046.intervention_rejected : Service.P046.trial.Disagrees Service.P046.intervention :=
  Service.P046.trial.reject Service.P046.checked Service.P046.intervention rfl
def Service.P046.ruleChange : Trial.Variant := ⟨1,[[1,20,1]]⟩
theorem Service.P046.ruleChange_rejected : Service.P046.trial.Disagrees Service.P046.ruleChange :=
  Service.P046.trial.reject Service.P046.checked Service.P046.ruleChange rfl

theorem Service.P047.sensitive : Service.P047.trial.Sensitive :=
  Service.P047.trial.change Service.P047.checked 0 1 rfl
def Service.P047.intervention : Trial.Variant := ⟨3,[[1,121,21]]⟩
theorem Service.P047.intervention_rejected : Service.P047.trial.Disagrees Service.P047.intervention :=
  Service.P047.trial.reject Service.P047.checked Service.P047.intervention rfl
def Service.P047.ruleChange : Trial.Variant := ⟨0,[[1,100,0]]⟩
theorem Service.P047.ruleChange_rejected : Service.P047.trial.Disagrees Service.P047.ruleChange :=
  Service.P047.trial.reject Service.P047.checked Service.P047.ruleChange rfl

theorem Service.P048.sensitive : Service.P048.trial.Sensitive :=
  Service.P048.trial.change Service.P048.checked 0 1 rfl
def Service.P048.intervention : Trial.Variant := ⟨0,[[100,0,0,100,0]]⟩
theorem Service.P048.intervention_rejected : Service.P048.trial.Disagrees Service.P048.intervention :=
  Service.P048.trial.reject Service.P048.checked Service.P048.intervention rfl
def Service.P048.ruleChange : Trial.Variant := ⟨0,[[100,110,0,0,0]]⟩
theorem Service.P048.ruleChange_rejected : Service.P048.trial.Disagrees Service.P048.ruleChange :=
  Service.P048.trial.reject Service.P048.checked Service.P048.ruleChange rfl

theorem Service.P049.sensitive : Service.P049.trial.Sensitive :=
  Service.P049.trial.change Service.P049.checked 0 1 rfl
def Service.P049.intervention : Trial.Variant := ⟨0,[[0,0,23,4,0,27]]⟩
theorem Service.P049.intervention_rejected : Service.P049.trial.Disagrees Service.P049.intervention :=
  Service.P049.trial.reject Service.P049.checked Service.P049.intervention rfl
def Service.P049.ruleChange : Trial.Variant := ⟨0,[[10,5,10,4,0,27]]⟩
theorem Service.P049.ruleChange_rejected : Service.P049.trial.Disagrees Service.P049.ruleChange :=
  Service.P049.trial.reject Service.P049.checked Service.P049.ruleChange rfl

theorem Allocation.P050.sensitive : Allocation.P050.trial.Sensitive :=
  Allocation.P050.trial.change Allocation.P050.checked 0 1 rfl
def Allocation.P050.intervention : Trial.Variant := ⟨0,[[1,30,0,30,40]]⟩
theorem Allocation.P050.intervention_rejected : Allocation.P050.trial.Disagrees Allocation.P050.intervention :=
  Allocation.P050.trial.reject Allocation.P050.checked Allocation.P050.intervention rfl
def Allocation.P050.ruleChange : Trial.Variant := ⟨0,[[1,30,0,30,40]]⟩
theorem Allocation.P050.ruleChange_rejected : Allocation.P050.trial.Disagrees Allocation.P050.ruleChange :=
  Allocation.P050.trial.reject Allocation.P050.checked Allocation.P050.ruleChange rfl

theorem Allocation.P051.sensitive : Allocation.P051.trial.Sensitive :=
  Allocation.P051.trial.change Allocation.P051.checked 0 1 rfl
def Allocation.P051.intervention : Trial.Variant := ⟨0,[[1,0,30,60,10]]⟩
theorem Allocation.P051.intervention_rejected : Allocation.P051.trial.Disagrees Allocation.P051.intervention :=
  Allocation.P051.trial.reject Allocation.P051.checked Allocation.P051.intervention rfl
def Allocation.P051.ruleChange : Trial.Variant := ⟨0,[[1,0,30,60,10]]⟩
theorem Allocation.P051.ruleChange_rejected : Allocation.P051.trial.Disagrees Allocation.P051.ruleChange :=
  Allocation.P051.trial.reject Allocation.P051.checked Allocation.P051.ruleChange rfl

theorem Allocation.P052.sensitive : Allocation.P052.trial.Sensitive :=
  Allocation.P052.trial.change Allocation.P052.checked 0 1 rfl
def Allocation.P052.intervention : Trial.Variant := ⟨1,[[1,15,10,25,0]]⟩
theorem Allocation.P052.intervention_rejected : Allocation.P052.trial.Disagrees Allocation.P052.intervention :=
  Allocation.P052.trial.reject Allocation.P052.checked Allocation.P052.intervention rfl
def Allocation.P052.ruleChange : Trial.Variant := ⟨0,[[1,16,16,16,0]]⟩
theorem Allocation.P052.ruleChange_rejected : Allocation.P052.trial.Disagrees Allocation.P052.ruleChange :=
  Allocation.P052.trial.reject Allocation.P052.checked Allocation.P052.ruleChange rfl

theorem Selection.P053.sensitive : Selection.P053.trial.Sensitive :=
  Selection.P053.trial.change Selection.P053.checked 0 1 rfl
def Selection.P053.intervention : Trial.Variant := ⟨1,[[20,1,7]]⟩
theorem Selection.P053.intervention_rejected : Selection.P053.trial.Disagrees Selection.P053.intervention :=
  Selection.P053.trial.reject Selection.P053.checked Selection.P053.intervention rfl
def Selection.P053.ruleChange : Trial.Variant := ⟨1,[[20,1,7]]⟩
theorem Selection.P053.ruleChange_rejected : Selection.P053.trial.Disagrees Selection.P053.ruleChange :=
  Selection.P053.trial.reject Selection.P053.checked Selection.P053.ruleChange rfl

theorem Selection.P054.sensitive : Selection.P054.trial.Sensitive :=
  Selection.P054.trial.change Selection.P054.checked 0 1 rfl
def Selection.P054.intervention : Trial.Variant := ⟨1,[[10,1,7]]⟩
theorem Selection.P054.intervention_rejected : Selection.P054.trial.Disagrees Selection.P054.intervention :=
  Selection.P054.trial.reject Selection.P054.checked Selection.P054.intervention rfl
def Selection.P054.ruleChange : Trial.Variant := ⟨0,[[10,0,0]]⟩
theorem Selection.P054.ruleChange_rejected : Selection.P054.trial.Disagrees Selection.P054.ruleChange :=
  Selection.P054.trial.reject Selection.P054.checked Selection.P054.ruleChange rfl

theorem Selection.P055.sensitive : Selection.P055.trial.Sensitive :=
  Selection.P055.trial.change Selection.P055.checked 0 1 rfl
def Selection.P055.intervention : Trial.Variant := ⟨1,[[0,1,0,0]]⟩
theorem Selection.P055.intervention_rejected : Selection.P055.trial.Disagrees Selection.P055.intervention :=
  Selection.P055.trial.reject Selection.P055.checked Selection.P055.intervention rfl
def Selection.P055.ruleChange : Trial.Variant := ⟨0,[[0,0,1,0]]⟩
theorem Selection.P055.ruleChange_rejected : Selection.P055.trial.Disagrees Selection.P055.ruleChange :=
  Selection.P055.trial.reject Selection.P055.checked Selection.P055.ruleChange rfl

theorem Selection.P056.sensitive : Selection.P056.trial.Sensitive :=
  Selection.P056.trial.change Selection.P056.checked 0 1 rfl
def Selection.P056.intervention : Trial.Variant := ⟨0,[[1,0,0,0]]⟩
theorem Selection.P056.intervention_rejected : Selection.P056.trial.Disagrees Selection.P056.intervention :=
  Selection.P056.trial.reject Selection.P056.checked Selection.P056.intervention rfl
def Selection.P056.ruleChange : Trial.Variant := ⟨0,[[1,0,0,0]]⟩
theorem Selection.P056.ruleChange_rejected : Selection.P056.trial.Disagrees Selection.P056.ruleChange :=
  Selection.P056.trial.reject Selection.P056.checked Selection.P056.ruleChange rfl

theorem Fractions.P057.sensitive : Fractions.P057.trial.Sensitive :=
  Fractions.P057.trial.change Fractions.P057.checked 0 1 rfl
def Fractions.P057.intervention : Trial.Variant := ⟨1,[[0,3,2,0,4],[1,2,1,0,4],[2,1,0,1,4]]⟩
theorem Fractions.P057.intervention_rejected : Fractions.P057.trial.Disagrees Fractions.P057.intervention :=
  Fractions.P057.trial.reject Fractions.P057.checked Fractions.P057.intervention rfl
def Fractions.P057.ruleChange : Trial.Variant := ⟨1,[[0,3,2,0,4],[1,2,1,0,4],[2,1,0,1,4]]⟩
theorem Fractions.P057.ruleChange_rejected : Fractions.P057.trial.Disagrees Fractions.P057.ruleChange :=
  Fractions.P057.trial.reject Fractions.P057.checked Fractions.P057.ruleChange rfl

theorem Fractions.P058.sensitive : Fractions.P058.trial.Sensitive :=
  Fractions.P058.trial.change Fractions.P058.checked 0 1 rfl
def Fractions.P058.intervention : Trial.Variant := ⟨5,[[1,100,1]]⟩
theorem Fractions.P058.intervention_rejected : Fractions.P058.trial.Disagrees Fractions.P058.intervention :=
  Fractions.P058.trial.reject Fractions.P058.checked Fractions.P058.intervention rfl
def Fractions.P058.ruleChange : Trial.Variant := ⟨2,[[0,50,0]]⟩
theorem Fractions.P058.ruleChange_rejected : Fractions.P058.trial.Disagrees Fractions.P058.ruleChange :=
  Fractions.P058.trial.reject Fractions.P058.checked Fractions.P058.ruleChange rfl

theorem Fractions.P059.sensitive : Fractions.P059.trial.Sensitive :=
  Fractions.P059.trial.change Fractions.P059.checked 0 1 rfl
def Fractions.P059.intervention : Trial.Variant := ⟨0,[[50,50,100]]⟩
theorem Fractions.P059.intervention_rejected : Fractions.P059.trial.Disagrees Fractions.P059.intervention :=
  Fractions.P059.trial.reject Fractions.P059.checked Fractions.P059.intervention rfl
def Fractions.P059.ruleChange : Trial.Variant := ⟨0,[[100,100,100]]⟩
theorem Fractions.P059.ruleChange_rejected : Fractions.P059.trial.Disagrees Fractions.P059.ruleChange :=
  Fractions.P059.trial.reject Fractions.P059.checked Fractions.P059.ruleChange rfl

theorem Demand.P060.sensitive : Demand.P060.trial.Sensitive :=
  Demand.P060.trial.change Demand.P060.checked 0 1 rfl
def Demand.P060.intervention : Trial.Variant := ⟨0,[[0,0,0,60]]⟩
theorem Demand.P060.intervention_rejected : Demand.P060.trial.Disagrees Demand.P060.intervention :=
  Demand.P060.trial.reject Demand.P060.checked Demand.P060.intervention rfl
def Demand.P060.ruleChange : Trial.Variant := ⟨0,[[0,0,0,60]]⟩
theorem Demand.P060.ruleChange_rejected : Demand.P060.trial.Disagrees Demand.P060.ruleChange :=
  Demand.P060.trial.reject Demand.P060.checked Demand.P060.ruleChange rfl

theorem Demand.P061.sensitive : Demand.P061.trial.Sensitive :=
  Demand.P061.trial.change Demand.P061.checked 0 1 rfl
def Demand.P061.intervention : Trial.Variant := ⟨0,[[180,0,0,0]]⟩
theorem Demand.P061.intervention_rejected : Demand.P061.trial.Disagrees Demand.P061.intervention :=
  Demand.P061.trial.reject Demand.P061.checked Demand.P061.intervention rfl
def Demand.P061.ruleChange : Trial.Variant := ⟨0,[[180,0,60,60]]⟩
theorem Demand.P061.ruleChange_rejected : Demand.P061.trial.Disagrees Demand.P061.ruleChange :=
  Demand.P061.trial.reject Demand.P061.checked Demand.P061.ruleChange rfl

theorem Demand.P062.sensitive : Demand.P062.trial.Sensitive :=
  Demand.P062.trial.change Demand.P062.checked 0 4 rfl
def Demand.P062.intervention : Trial.Variant := ⟨0,[[0,0,60]]⟩
theorem Demand.P062.intervention_rejected : Demand.P062.trial.Disagrees Demand.P062.intervention :=
  Demand.P062.trial.reject Demand.P062.checked Demand.P062.intervention rfl
def Demand.P062.ruleChange : Trial.Variant := ⟨4,[[0,1,59]]⟩
theorem Demand.P062.ruleChange_rejected : Demand.P062.trial.Disagrees Demand.P062.ruleChange :=
  Demand.P062.trial.reject Demand.P062.checked Demand.P062.ruleChange rfl

theorem Recourse.P063.sensitive : Recourse.P063.trial.Sensitive :=
  Recourse.P063.trial.change Recourse.P063.checked 0 1 rfl
def Recourse.P063.intervention : Trial.Variant := ⟨0,[[120,120,120,0,0]]⟩
theorem Recourse.P063.intervention_rejected : Recourse.P063.trial.Disagrees Recourse.P063.intervention :=
  Recourse.P063.trial.reject Recourse.P063.checked Recourse.P063.intervention rfl
def Recourse.P063.ruleChange : Trial.Variant := ⟨0,[[120,120,120,0,0]]⟩
theorem Recourse.P063.ruleChange_rejected : Recourse.P063.trial.Disagrees Recourse.P063.ruleChange :=
  Recourse.P063.trial.reject Recourse.P063.checked Recourse.P063.ruleChange rfl

theorem Recourse.P064.sensitive : Recourse.P064.trial.Sensitive :=
  Recourse.P064.trial.change Recourse.P064.checked 0 1 rfl
def Recourse.P064.intervention : Trial.Variant := ⟨2,[[41,40,39]]⟩
theorem Recourse.P064.intervention_rejected : Recourse.P064.trial.Disagrees Recourse.P064.intervention :=
  Recourse.P064.trial.reject Recourse.P064.checked Recourse.P064.intervention rfl
def Recourse.P064.ruleChange : Trial.Variant := ⟨2,[[40,40,39],[40,40,39]]⟩
theorem Recourse.P064.ruleChange_rejected : Recourse.P064.trial.Disagrees Recourse.P064.ruleChange :=
  Recourse.P064.trial.reject Recourse.P064.checked Recourse.P064.ruleChange rfl

theorem Recourse.P065.sensitive : Recourse.P065.trial.Sensitive :=
  Recourse.P065.trial.change Recourse.P065.checked 0 2 rfl
def Recourse.P065.intervention : Trial.Variant := ⟨0,[[0,0,0,0,0]]⟩
theorem Recourse.P065.intervention_rejected : Recourse.P065.trial.Disagrees Recourse.P065.intervention :=
  Recourse.P065.trial.reject Recourse.P065.checked Recourse.P065.intervention rfl
def Recourse.P065.ruleChange : Trial.Variant := ⟨4,[[1,40,40,0,0]]⟩
theorem Recourse.P065.ruleChange_rejected : Recourse.P065.trial.Disagrees Recourse.P065.ruleChange :=
  Recourse.P065.trial.reject Recourse.P065.checked Recourse.P065.ruleChange rfl

theorem Claimants.P066.sensitive : Claimants.P066.trial.Sensitive :=
  Claimants.P066.trial.change Claimants.P066.checked 0 1 rfl
def Claimants.P066.intervention : Trial.Variant := ⟨3,[[0,1,0,0]]⟩
theorem Claimants.P066.intervention_rejected : Claimants.P066.trial.Disagrees Claimants.P066.intervention :=
  Claimants.P066.trial.reject Claimants.P066.checked Claimants.P066.intervention rfl
def Claimants.P066.ruleChange : Trial.Variant := ⟨3,[[0,1,0,0]]⟩
theorem Claimants.P066.ruleChange_rejected : Claimants.P066.trial.Disagrees Claimants.P066.ruleChange :=
  Claimants.P066.trial.reject Claimants.P066.checked Claimants.P066.ruleChange rfl

theorem Claimants.P067.sensitive : Claimants.P067.trial.Sensitive :=
  Claimants.P067.trial.change Claimants.P067.checked 0 1 rfl
def Claimants.P067.intervention : Trial.Variant := ⟨0,[[1,1,1,0]]⟩
theorem Claimants.P067.intervention_rejected : Claimants.P067.trial.Disagrees Claimants.P067.intervention :=
  Claimants.P067.trial.reject Claimants.P067.checked Claimants.P067.intervention rfl
def Claimants.P067.ruleChange : Trial.Variant := ⟨0,[[0,0,0,1]]⟩
theorem Claimants.P067.ruleChange_rejected : Claimants.P067.trial.Disagrees Claimants.P067.ruleChange :=
  Claimants.P067.trial.reject Claimants.P067.checked Claimants.P067.ruleChange rfl

theorem Claimants.P068.sensitive : Claimants.P068.trial.Sensitive :=
  Claimants.P068.trial.change Claimants.P068.checked 0 1 rfl
def Claimants.P068.intervention : Trial.Variant := ⟨3,[[60,0,0,0,1]]⟩
theorem Claimants.P068.intervention_rejected : Claimants.P068.trial.Disagrees Claimants.P068.intervention :=
  Claimants.P068.trial.reject Claimants.P068.checked Claimants.P068.intervention rfl
def Claimants.P068.ruleChange : Trial.Variant := ⟨3,[[60,0,0,0,1]]⟩
theorem Claimants.P068.ruleChange_rejected : Claimants.P068.trial.Disagrees Claimants.P068.ruleChange :=
  Claimants.P068.trial.reject Claimants.P068.checked Claimants.P068.ruleChange rfl

theorem Claimants.P069.sensitive : Claimants.P069.trial.Sensitive :=
  Claimants.P069.trial.change Claimants.P069.checked 0 1 rfl
def Claimants.P069.intervention : Trial.Variant := ⟨0,[[20,0,0,20,20]]⟩
theorem Claimants.P069.intervention_rejected : Claimants.P069.trial.Disagrees Claimants.P069.intervention :=
  Claimants.P069.trial.reject Claimants.P069.checked Claimants.P069.intervention rfl
def Claimants.P069.ruleChange : Trial.Variant := ⟨1,[[0,0,0,0,0]]⟩
theorem Claimants.P069.ruleChange_rejected : Claimants.P069.trial.Disagrees Claimants.P069.ruleChange :=
  Claimants.P069.trial.reject Claimants.P069.checked Claimants.P069.ruleChange rfl

theorem DepositRoute.P070.sensitive : DepositRoute.P070.trial.Sensitive :=
  DepositRoute.P070.trial.change DepositRoute.P070.checked 0 1 rfl
def DepositRoute.P070.intervention : Trial.Variant := ⟨1,[[1,100,0]]⟩
theorem DepositRoute.P070.intervention_rejected : DepositRoute.P070.trial.Disagrees DepositRoute.P070.intervention :=
  DepositRoute.P070.trial.reject DepositRoute.P070.checked DepositRoute.P070.intervention rfl
def DepositRoute.P070.ruleChange : Trial.Variant := ⟨3,[[0,0,100]]⟩
theorem DepositRoute.P070.ruleChange_rejected : DepositRoute.P070.trial.Disagrees DepositRoute.P070.ruleChange :=
  DepositRoute.P070.trial.reject DepositRoute.P070.checked DepositRoute.P070.ruleChange rfl

theorem DepositRoute.P071.sensitive : DepositRoute.P071.trial.Sensitive :=
  DepositRoute.P071.trial.change DepositRoute.P071.checked 0 1 rfl
def DepositRoute.P071.intervention : Trial.Variant := ⟨1,[[1,100,0]]⟩
theorem DepositRoute.P071.intervention_rejected : DepositRoute.P071.trial.Disagrees DepositRoute.P071.intervention :=
  DepositRoute.P071.trial.reject DepositRoute.P071.checked DepositRoute.P071.intervention rfl
def DepositRoute.P071.ruleChange : Trial.Variant := ⟨0,[[0,0,100]]⟩
theorem DepositRoute.P071.ruleChange_rejected : DepositRoute.P071.trial.Disagrees DepositRoute.P071.ruleChange :=
  DepositRoute.P071.trial.reject DepositRoute.P071.checked DepositRoute.P071.ruleChange rfl

theorem DepositRoute.P072.sensitive : DepositRoute.P072.trial.Sensitive :=
  DepositRoute.P072.trial.change DepositRoute.P072.checked 0 1 rfl
def DepositRoute.P072.intervention : Trial.Variant := ⟨1,[[1,100,0]]⟩
theorem DepositRoute.P072.intervention_rejected : DepositRoute.P072.trial.Disagrees DepositRoute.P072.intervention :=
  DepositRoute.P072.trial.reject DepositRoute.P072.checked DepositRoute.P072.intervention rfl
def DepositRoute.P072.ruleChange : Trial.Variant := ⟨2,[[1,100,0]]⟩
theorem DepositRoute.P072.ruleChange_rejected : DepositRoute.P072.trial.Disagrees DepositRoute.P072.ruleChange :=
  DepositRoute.P072.trial.reject DepositRoute.P072.checked DepositRoute.P072.ruleChange rfl

theorem DepositRoute.P073.sensitive : DepositRoute.P073.trial.Sensitive :=
  DepositRoute.P073.trial.change DepositRoute.P073.checked 0 1 rfl
def DepositRoute.P073.intervention : Trial.Variant := ⟨2,[[1,100,0]]⟩
theorem DepositRoute.P073.intervention_rejected : DepositRoute.P073.trial.Disagrees DepositRoute.P073.intervention :=
  DepositRoute.P073.trial.reject DepositRoute.P073.checked DepositRoute.P073.intervention rfl
def DepositRoute.P073.ruleChange : Trial.Variant := ⟨0,[[0,0,100]]⟩
theorem DepositRoute.P073.ruleChange_rejected : DepositRoute.P073.trial.Disagrees DepositRoute.P073.ruleChange :=
  DepositRoute.P073.trial.reject DepositRoute.P073.checked DepositRoute.P073.ruleChange rfl

theorem DepositRoute.P074.sensitive : DepositRoute.P074.trial.Sensitive :=
  DepositRoute.P074.trial.change DepositRoute.P074.checked 0 1 rfl
def DepositRoute.P074.intervention : Trial.Variant := ⟨0,[[0,0,100]]⟩
theorem DepositRoute.P074.intervention_rejected : DepositRoute.P074.trial.Disagrees DepositRoute.P074.intervention :=
  DepositRoute.P074.trial.reject DepositRoute.P074.checked DepositRoute.P074.intervention rfl
def DepositRoute.P074.ruleChange : Trial.Variant := ⟨0,[[0,0,100]]⟩
theorem DepositRoute.P074.ruleChange_rejected : DepositRoute.P074.trial.Disagrees DepositRoute.P074.ruleChange :=
  DepositRoute.P074.trial.reject DepositRoute.P074.checked DepositRoute.P074.ruleChange rfl

theorem DepositRoute.P075.sensitive : DepositRoute.P075.trial.Sensitive :=
  DepositRoute.P075.trial.change DepositRoute.P075.checked 0 1 rfl
def DepositRoute.P075.intervention : Trial.Variant := ⟨1,[[1,100,0]]⟩
theorem DepositRoute.P075.intervention_rejected : DepositRoute.P075.trial.Disagrees DepositRoute.P075.intervention :=
  DepositRoute.P075.trial.reject DepositRoute.P075.checked DepositRoute.P075.intervention rfl
def DepositRoute.P075.ruleChange : Trial.Variant := ⟨5,[[1,100,0]]⟩
theorem DepositRoute.P075.ruleChange_rejected : DepositRoute.P075.trial.Disagrees DepositRoute.P075.ruleChange :=
  DepositRoute.P075.trial.reject DepositRoute.P075.checked DepositRoute.P075.ruleChange rfl

theorem DepositAfter.P076.sensitive : DepositAfter.P076.trial.Sensitive :=
  DepositAfter.P076.trial.change DepositAfter.P076.checked 0 4 rfl
def DepositAfter.P076.intervention : Trial.Variant := ⟨0,[[100,1,0,0,100]]⟩
theorem DepositAfter.P076.intervention_rejected : DepositAfter.P076.trial.Disagrees DepositAfter.P076.intervention :=
  DepositAfter.P076.trial.reject DepositAfter.P076.checked DepositAfter.P076.intervention rfl
def DepositAfter.P076.ruleChange : Trial.Variant := ⟨0,[[100,1,10,7,100]]⟩
theorem DepositAfter.P076.ruleChange_rejected : DepositAfter.P076.trial.Disagrees DepositAfter.P076.ruleChange :=
  DepositAfter.P076.trial.reject DepositAfter.P076.checked DepositAfter.P076.ruleChange rfl

theorem DepositAfter.P077.sensitive : DepositAfter.P077.trial.Sensitive :=
  DepositAfter.P077.trial.change DepositAfter.P077.checked 0 2 rfl
def DepositAfter.P077.intervention : Trial.Variant := ⟨3,[[0,100,0,20]]⟩
theorem DepositAfter.P077.intervention_rejected : DepositAfter.P077.trial.Disagrees DepositAfter.P077.intervention :=
  DepositAfter.P077.trial.reject DepositAfter.P077.checked DepositAfter.P077.intervention rfl
def DepositAfter.P077.ruleChange : Trial.Variant := ⟨1,[[100,100,1,20]]⟩
theorem DepositAfter.P077.ruleChange_rejected : DepositAfter.P077.trial.Disagrees DepositAfter.P077.ruleChange :=
  DepositAfter.P077.trial.reject DepositAfter.P077.checked DepositAfter.P077.ruleChange rfl

theorem Exchange.P078.sensitive : Exchange.P078.trial.Sensitive :=
  Exchange.P078.trial.change Exchange.P078.checked 0 2 rfl
def Exchange.P078.intervention : Trial.Variant := ⟨4,[[0,1,16]]⟩
theorem Exchange.P078.intervention_rejected : Exchange.P078.trial.Disagrees Exchange.P078.intervention :=
  Exchange.P078.trial.reject Exchange.P078.checked Exchange.P078.intervention rfl
def Exchange.P078.ruleChange : Trial.Variant := ⟨4,[[0,1,16]]⟩
theorem Exchange.P078.ruleChange_rejected : Exchange.P078.trial.Disagrees Exchange.P078.ruleChange :=
  Exchange.P078.trial.reject Exchange.P078.checked Exchange.P078.ruleChange rfl

theorem Exchange.P079.sensitive : Exchange.P079.trial.Sensitive :=
  Exchange.P079.trial.change Exchange.P079.checked 0 1 rfl
def Exchange.P079.intervention : Trial.Variant := ⟨1,[[1,40,4]]⟩
theorem Exchange.P079.intervention_rejected : Exchange.P079.trial.Disagrees Exchange.P079.intervention :=
  Exchange.P079.trial.reject Exchange.P079.checked Exchange.P079.intervention rfl
def Exchange.P079.ruleChange : Trial.Variant := ⟨3,[[0,0,4]]⟩
theorem Exchange.P079.ruleChange_rejected : Exchange.P079.trial.Disagrees Exchange.P079.ruleChange :=
  Exchange.P079.trial.reject Exchange.P079.checked Exchange.P079.ruleChange rfl

theorem Exchange.P080.sensitive : Exchange.P080.trial.Sensitive :=
  Exchange.P080.trial.change Exchange.P080.checked 0 1 rfl
def Exchange.P080.intervention : Trial.Variant := ⟨0,[[30,30,10,20]]⟩
theorem Exchange.P080.intervention_rejected : Exchange.P080.trial.Disagrees Exchange.P080.intervention :=
  Exchange.P080.trial.reject Exchange.P080.checked Exchange.P080.intervention rfl
def Exchange.P080.ruleChange : Trial.Variant := ⟨0,[[30,30,10,20]]⟩
theorem Exchange.P080.ruleChange_rejected : Exchange.P080.trial.Disagrees Exchange.P080.ruleChange :=
  Exchange.P080.trial.reject Exchange.P080.checked Exchange.P080.ruleChange rfl

theorem Exchange.P081.sensitive : Exchange.P081.trial.Sensitive :=
  Exchange.P081.trial.change Exchange.P081.checked 0 1 rfl
def Exchange.P081.intervention : Trial.Variant := ⟨2,[[3,0,0,0]]⟩
theorem Exchange.P081.intervention_rejected : Exchange.P081.trial.Disagrees Exchange.P081.intervention :=
  Exchange.P081.trial.reject Exchange.P081.checked Exchange.P081.intervention rfl
def Exchange.P081.ruleChange : Trial.Variant := ⟨2,[[3,0,0,0]]⟩
theorem Exchange.P081.ruleChange_rejected : Exchange.P081.trial.Disagrees Exchange.P081.ruleChange :=
  Exchange.P081.trial.reject Exchange.P081.checked Exchange.P081.ruleChange rfl

theorem Exchange.P082.sensitive : Exchange.P082.trial.Sensitive :=
  Exchange.P082.trial.change Exchange.P082.checked 0 1 rfl
def Exchange.P082.intervention : Trial.Variant := ⟨0,[[20,20,2]]⟩
theorem Exchange.P082.intervention_rejected : Exchange.P082.trial.Disagrees Exchange.P082.intervention :=
  Exchange.P082.trial.reject Exchange.P082.checked Exchange.P082.intervention rfl
def Exchange.P082.ruleChange : Trial.Variant := ⟨0,[[20,20,2]]⟩
theorem Exchange.P082.ruleChange_rejected : Exchange.P082.trial.Disagrees Exchange.P082.ruleChange :=
  Exchange.P082.trial.reject Exchange.P082.checked Exchange.P082.ruleChange rfl

theorem Backing.P083.sensitive : Backing.P083.trial.Sensitive :=
  Backing.P083.trial.change Backing.P083.checked 0 1 rfl
def Backing.P083.intervention : Trial.Variant := ⟨1,[[80,80,1,60]]⟩
theorem Backing.P083.intervention_rejected : Backing.P083.trial.Disagrees Backing.P083.intervention :=
  Backing.P083.trial.reject Backing.P083.checked Backing.P083.intervention rfl
def Backing.P083.ruleChange : Trial.Variant := ⟨0,[[80,80,1,80]]⟩
theorem Backing.P083.ruleChange_rejected : Backing.P083.trial.Disagrees Backing.P083.ruleChange :=
  Backing.P083.trial.reject Backing.P083.checked Backing.P083.ruleChange rfl

theorem Backing.P084.sensitive : Backing.P084.trial.Sensitive :=
  Backing.P084.trial.change Backing.P084.checked 0 1 rfl
def Backing.P084.intervention : Trial.Variant := ⟨0,[[1,60,80,20]]⟩
theorem Backing.P084.intervention_rejected : Backing.P084.trial.Disagrees Backing.P084.intervention :=
  Backing.P084.trial.reject Backing.P084.checked Backing.P084.intervention rfl
def Backing.P084.ruleChange : Trial.Variant := ⟨4,[[1,60,20,0]]⟩
theorem Backing.P084.ruleChange_rejected : Backing.P084.trial.Disagrees Backing.P084.ruleChange :=
  Backing.P084.trial.reject Backing.P084.checked Backing.P084.ruleChange rfl

theorem Backing.P085.sensitive : Backing.P085.trial.Sensitive :=
  Backing.P085.trial.change Backing.P085.checked 0 1 rfl
def Backing.P085.intervention : Trial.Variant := ⟨1,[[80,80,2,60]]⟩
theorem Backing.P085.intervention_rejected : Backing.P085.trial.Disagrees Backing.P085.intervention :=
  Backing.P085.trial.reject Backing.P085.checked Backing.P085.intervention rfl
def Backing.P085.ruleChange : Trial.Variant := ⟨1,[[80,80,2,60]]⟩
theorem Backing.P085.ruleChange_rejected : Backing.P085.trial.Disagrees Backing.P085.ruleChange :=
  Backing.P085.trial.reject Backing.P085.checked Backing.P085.ruleChange rfl

theorem Backing.P086.sensitive : Backing.P086.trial.Sensitive :=
  Backing.P086.trial.change Backing.P086.checked 1 2 rfl
def Backing.P086.intervention : Trial.Variant := ⟨0,[[0,0,0,0]]⟩
theorem Backing.P086.intervention_rejected : Backing.P086.trial.Disagrees Backing.P086.intervention :=
  Backing.P086.trial.reject Backing.P086.checked Backing.P086.intervention rfl
def Backing.P086.ruleChange : Trial.Variant := ⟨0,[[0,0,0,0]]⟩
theorem Backing.P086.ruleChange_rejected : Backing.P086.trial.Disagrees Backing.P086.ruleChange :=
  Backing.P086.trial.reject Backing.P086.checked Backing.P086.ruleChange rfl

theorem Penalties.P087.sensitive : Penalties.P087.trial.Sensitive :=
  Penalties.P087.trial.change Penalties.P087.checked 1 2 rfl
def Penalties.P087.intervention : Trial.Variant := ⟨1,[[200100,0,1500]]⟩
theorem Penalties.P087.intervention_rejected : Penalties.P087.trial.Disagrees Penalties.P087.intervention :=
  Penalties.P087.trial.reject Penalties.P087.checked Penalties.P087.intervention rfl
def Penalties.P087.ruleChange : Trial.Variant := ⟨0,[[150000,50000,1500]]⟩
theorem Penalties.P087.ruleChange_rejected : Penalties.P087.trial.Disagrees Penalties.P087.ruleChange :=
  Penalties.P087.trial.reject Penalties.P087.checked Penalties.P087.ruleChange rfl

theorem Penalties.P088.sensitive : Penalties.P088.trial.Sensitive :=
  Penalties.P088.trial.change Penalties.P088.checked 0 1 rfl
def Penalties.P088.intervention : Trial.Variant := ⟨1,[[0,0,1000]]⟩
theorem Penalties.P088.intervention_rejected : Penalties.P088.trial.Disagrees Penalties.P088.intervention :=
  Penalties.P088.trial.reject Penalties.P088.checked Penalties.P088.intervention rfl
def Penalties.P088.ruleChange : Trial.Variant := ⟨2,[[1,30,1030]]⟩
theorem Penalties.P088.ruleChange_rejected : Penalties.P088.trial.Disagrees Penalties.P088.ruleChange :=
  Penalties.P088.trial.reject Penalties.P088.checked Penalties.P088.ruleChange rfl

theorem Penalties.P089.sensitive : Penalties.P089.trial.Sensitive :=
  Penalties.P089.trial.change Penalties.P089.checked 0 1 rfl
def Penalties.P089.intervention : Trial.Variant := ⟨4,[[1,5,0]]⟩
theorem Penalties.P089.intervention_rejected : Penalties.P089.trial.Disagrees Penalties.P089.intervention :=
  Penalties.P089.trial.reject Penalties.P089.checked Penalties.P089.intervention rfl
def Penalties.P089.ruleChange : Trial.Variant := ⟨1,[[1,5,0]]⟩
theorem Penalties.P089.ruleChange_rejected : Penalties.P089.trial.Disagrees Penalties.P089.ruleChange :=
  Penalties.P089.trial.reject Penalties.P089.checked Penalties.P089.ruleChange rfl

theorem Penalties.P090.sensitive : Penalties.P090.trial.Sensitive :=
  Penalties.P090.trial.change Penalties.P090.checked 0 2 rfl
def Penalties.P090.intervention : Trial.Variant := ⟨3,[[3,200,200000]]⟩
theorem Penalties.P090.intervention_rejected : Penalties.P090.trial.Disagrees Penalties.P090.intervention :=
  Penalties.P090.trial.reject Penalties.P090.checked Penalties.P090.intervention rfl
def Penalties.P090.ruleChange : Trial.Variant := ⟨4,[[3,0,50000]]⟩
theorem Penalties.P090.ruleChange_rejected : Penalties.P090.trial.Disagrees Penalties.P090.ruleChange :=
  Penalties.P090.trial.reject Penalties.P090.checked Penalties.P090.ruleChange rfl

theorem Penalties.P091.sensitive : Penalties.P091.trial.Sensitive :=
  Penalties.P091.trial.change Penalties.P091.checked 0 1 rfl
def Penalties.P091.intervention : Trial.Variant := ⟨1,[[3,200,58000]]⟩
theorem Penalties.P091.intervention_rejected : Penalties.P091.trial.Disagrees Penalties.P091.intervention :=
  Penalties.P091.trial.reject Penalties.P091.checked Penalties.P091.intervention rfl
def Penalties.P091.ruleChange : Trial.Variant := ⟨2,[[3,200,58000]]⟩
theorem Penalties.P091.ruleChange_rejected : Penalties.P091.trial.Disagrees Penalties.P091.ruleChange :=
  Penalties.P091.trial.reject Penalties.P091.checked Penalties.P091.ruleChange rfl

theorem Reduction.P092.sensitive : Reduction.P092.trial.Sensitive :=
  Reduction.P092.trial.change Reduction.P092.checked 0 1 rfl
def Reduction.P092.intervention : Trial.Variant := ⟨4,[[1,1,0],[1,2,0]]⟩
theorem Reduction.P092.intervention_rejected : Reduction.P092.trial.Disagrees Reduction.P092.intervention :=
  Reduction.P092.trial.reject Reduction.P092.checked Reduction.P092.intervention rfl
def Reduction.P092.ruleChange : Trial.Variant := ⟨1,[[1,1,0],[1,2,0]]⟩
theorem Reduction.P092.ruleChange_rejected : Reduction.P092.trial.Disagrees Reduction.P092.ruleChange :=
  Reduction.P092.trial.reject Reduction.P092.checked Reduction.P092.ruleChange rfl

theorem Reduction.P093.sensitive : Reduction.P093.trial.Sensitive :=
  Reduction.P093.trial.change Reduction.P093.checked 0 1 rfl
def Reduction.P093.intervention : Trial.Variant := ⟨0,[[1,0,0]]⟩
theorem Reduction.P093.intervention_rejected : Reduction.P093.trial.Disagrees Reduction.P093.intervention :=
  Reduction.P093.trial.reject Reduction.P093.checked Reduction.P093.intervention rfl
def Reduction.P093.ruleChange : Trial.Variant := ⟨0,[[1,1,0],[1,1,0]]⟩
theorem Reduction.P093.ruleChange_rejected : Reduction.P093.trial.Disagrees Reduction.P093.ruleChange :=
  Reduction.P093.trial.reject Reduction.P093.checked Reduction.P093.ruleChange rfl

theorem Reduction.P094.sensitive : Reduction.P094.trial.Sensitive :=
  Reduction.P094.trial.change Reduction.P094.checked 0 1 rfl
def Reduction.P094.intervention : Trial.Variant := ⟨0,[[15,40,55,55]]⟩
theorem Reduction.P094.intervention_rejected : Reduction.P094.trial.Disagrees Reduction.P094.intervention :=
  Reduction.P094.trial.reject Reduction.P094.checked Reduction.P094.intervention rfl
def Reduction.P094.ruleChange : Trial.Variant := ⟨8,[[15,25,40,40]]⟩
theorem Reduction.P094.ruleChange_rejected : Reduction.P094.trial.Disagrees Reduction.P094.ruleChange :=
  Reduction.P094.trial.reject Reduction.P094.checked Reduction.P094.ruleChange rfl

theorem SuretyForm.P095.sensitive : SuretyForm.P095.trial.Sensitive :=
  SuretyForm.P095.trial.change SuretyForm.P095.checked 0 2 rfl
def SuretyForm.P095.intervention : Trial.Variant := ⟨1,[[0,0,6]]⟩
theorem SuretyForm.P095.intervention_rejected : SuretyForm.P095.trial.Disagrees SuretyForm.P095.intervention :=
  SuretyForm.P095.trial.reject SuretyForm.P095.checked SuretyForm.P095.intervention rfl
def SuretyForm.P095.ruleChange : Trial.Variant := ⟨3,[[1,70,0]]⟩
theorem SuretyForm.P095.ruleChange_rejected : SuretyForm.P095.trial.Disagrees SuretyForm.P095.ruleChange :=
  SuretyForm.P095.trial.reject SuretyForm.P095.checked SuretyForm.P095.ruleChange rfl

theorem SuretyForm.P096.sensitive : SuretyForm.P096.trial.Sensitive :=
  SuretyForm.P096.trial.change SuretyForm.P096.checked 0 1 rfl
def SuretyForm.P096.intervention : Trial.Variant := ⟨1,[[1,70,0]]⟩
theorem SuretyForm.P096.intervention_rejected : SuretyForm.P096.trial.Disagrees SuretyForm.P096.intervention :=
  SuretyForm.P096.trial.reject SuretyForm.P096.checked SuretyForm.P096.intervention rfl
def SuretyForm.P096.ruleChange : Trial.Variant := ⟨2,[[0,0,5]]⟩
theorem SuretyForm.P096.ruleChange_rejected : SuretyForm.P096.trial.Disagrees SuretyForm.P096.ruleChange :=
  SuretyForm.P096.trial.reject SuretyForm.P096.checked SuretyForm.P096.ruleChange rfl

theorem SuretyForm.P097.sensitive : SuretyForm.P097.trial.Sensitive :=
  SuretyForm.P097.trial.change SuretyForm.P097.checked 0 1 rfl
def SuretyForm.P097.intervention : Trial.Variant := ⟨1,[[1,70,2]]⟩
theorem SuretyForm.P097.intervention_rejected : SuretyForm.P097.trial.Disagrees SuretyForm.P097.intervention :=
  SuretyForm.P097.trial.reject SuretyForm.P097.checked SuretyForm.P097.intervention rfl
def SuretyForm.P097.ruleChange : Trial.Variant := ⟨3,[[1,70,2]]⟩
theorem SuretyForm.P097.ruleChange_rejected : SuretyForm.P097.trial.Disagrees SuretyForm.P097.ruleChange :=
  SuretyForm.P097.trial.reject SuretyForm.P097.checked SuretyForm.P097.ruleChange rfl

theorem SuretyForm.P098.sensitive : SuretyForm.P098.trial.Sensitive :=
  SuretyForm.P098.trial.change SuretyForm.P098.checked 0 1 rfl
def SuretyForm.P098.intervention : Trial.Variant := ⟨3,[[1,150,0]]⟩
theorem SuretyForm.P098.intervention_rejected : SuretyForm.P098.trial.Disagrees SuretyForm.P098.intervention :=
  SuretyForm.P098.trial.reject SuretyForm.P098.checked SuretyForm.P098.intervention rfl
def SuretyForm.P098.ruleChange : Trial.Variant := ⟨2,[[1,90,0]]⟩
theorem SuretyForm.P098.ruleChange_rejected : SuretyForm.P098.trial.Disagrees SuretyForm.P098.ruleChange :=
  SuretyForm.P098.trial.reject SuretyForm.P098.checked SuretyForm.P098.ruleChange rfl

theorem SuretyScope.P099.sensitive : SuretyScope.P099.trial.Sensitive :=
  SuretyScope.P099.trial.change SuretyScope.P099.checked 0 1 rfl
def SuretyScope.P099.intervention : Trial.Variant := ⟨4,[[70,70,1]]⟩
theorem SuretyScope.P099.intervention_rejected : SuretyScope.P099.trial.Disagrees SuretyScope.P099.intervention :=
  SuretyScope.P099.trial.reject SuretyScope.P099.checked SuretyScope.P099.intervention rfl
def SuretyScope.P099.ruleChange : Trial.Variant := ⟨3,[[70,0,0]]⟩
theorem SuretyScope.P099.ruleChange_rejected : SuretyScope.P099.trial.Disagrees SuretyScope.P099.ruleChange :=
  SuretyScope.P099.trial.reject SuretyScope.P099.checked SuretyScope.P099.ruleChange rfl

theorem SuretyScope.P100.sensitive : SuretyScope.P100.trial.Sensitive :=
  SuretyScope.P100.trial.change SuretyScope.P100.checked 0 1 rfl
def SuretyScope.P100.intervention : Trial.Variant := ⟨1,[[60,120,60,60]]⟩
theorem SuretyScope.P100.intervention_rejected : SuretyScope.P100.trial.Disagrees SuretyScope.P100.intervention :=
  SuretyScope.P100.trial.reject SuretyScope.P100.checked SuretyScope.P100.intervention rfl
def SuretyScope.P100.ruleChange : Trial.Variant := ⟨0,[[90,120,90,30]]⟩
theorem SuretyScope.P100.ruleChange_rejected : SuretyScope.P100.trial.Disagrees SuretyScope.P100.ruleChange :=
  SuretyScope.P100.trial.reject SuretyScope.P100.checked SuretyScope.P100.ruleChange rfl

theorem SuretyScope.P101.sensitive : SuretyScope.P101.trial.Sensitive :=
  SuretyScope.P101.trial.change SuretyScope.P101.checked 0 2 rfl
def SuretyScope.P101.intervention : Trial.Variant := ⟨2,[[1,1,0,0,0]]⟩
theorem SuretyScope.P101.intervention_rejected : SuretyScope.P101.trial.Disagrees SuretyScope.P101.intervention :=
  SuretyScope.P101.trial.reject SuretyScope.P101.checked SuretyScope.P101.intervention rfl
def SuretyScope.P101.ruleChange : Trial.Variant := ⟨0,[[1,1,20,0,0]]⟩
theorem SuretyScope.P101.ruleChange_rejected : SuretyScope.P101.trial.Disagrees SuretyScope.P101.ruleChange :=
  SuretyScope.P101.trial.reject SuretyScope.P101.checked SuretyScope.P101.ruleChange rfl

theorem SuretyScope.P102.sensitive : SuretyScope.P102.trial.Sensitive :=
  SuretyScope.P102.trial.change SuretyScope.P102.checked 0 1 rfl
def SuretyScope.P102.intervention : Trial.Variant := ⟨2,[[40,30,70]]⟩
theorem SuretyScope.P102.intervention_rejected : SuretyScope.P102.trial.Disagrees SuretyScope.P102.intervention :=
  SuretyScope.P102.trial.reject SuretyScope.P102.checked SuretyScope.P102.intervention rfl
def SuretyScope.P102.ruleChange : Trial.Variant := ⟨1,[[40,30,70]]⟩
theorem SuretyScope.P102.ruleChange_rejected : SuretyScope.P102.trial.Disagrees SuretyScope.P102.ruleChange :=
  SuretyScope.P102.trial.reject SuretyScope.P102.checked SuretyScope.P102.ruleChange rfl

theorem Plea.P103.sensitive : Plea.P103.trial.Sensitive :=
  Plea.P103.trial.change Plea.P103.checked 0 1 rfl
def Plea.P103.intervention : Trial.Variant := ⟨0,[[1,70,0]]⟩
theorem Plea.P103.intervention_rejected : Plea.P103.trial.Disagrees Plea.P103.intervention :=
  Plea.P103.trial.reject Plea.P103.checked Plea.P103.intervention rfl
def Plea.P103.ruleChange : Trial.Variant := ⟨1,[[1,0,70]]⟩
theorem Plea.P103.ruleChange_rejected : Plea.P103.trial.Disagrees Plea.P103.ruleChange :=
  Plea.P103.trial.reject Plea.P103.checked Plea.P103.ruleChange rfl

theorem Plea.P104.sensitive : Plea.P104.trial.Sensitive :=
  Plea.P104.trial.change Plea.P104.checked 0 1 rfl
def Plea.P104.intervention : Trial.Variant := ⟨0,[[1,2,4],[2,2,3],[3,2,2]]⟩
theorem Plea.P104.intervention_rejected : Plea.P104.trial.Disagrees Plea.P104.intervention :=
  Plea.P104.trial.reject Plea.P104.checked Plea.P104.intervention rfl
def Plea.P104.ruleChange : Trial.Variant := ⟨2,[[0,0,7],[1,0,7],[2,0,7],[3,0,7]]⟩
theorem Plea.P104.ruleChange_rejected : Plea.P104.trial.Disagrees Plea.P104.ruleChange :=
  Plea.P104.trial.reject Plea.P104.checked Plea.P104.ruleChange rfl

theorem Plea.P105.sensitive : Plea.P105.trial.Sensitive :=
  Plea.P105.trial.change Plea.P105.checked 0 1 rfl
def Plea.P105.intervention : Trial.Variant := ⟨2,[[40,10,0]]⟩
theorem Plea.P105.intervention_rejected : Plea.P105.trial.Disagrees Plea.P105.intervention :=
  Plea.P105.trial.reject Plea.P105.checked Plea.P105.intervention rfl
def Plea.P105.ruleChange : Trial.Variant := ⟨2,[[40,10,0]]⟩
theorem Plea.P105.ruleChange_rejected : Plea.P105.trial.Disagrees Plea.P105.ruleChange :=
  Plea.P105.trial.reject Plea.P105.checked Plea.P105.ruleChange rfl

theorem Plea.P106.sensitive : Plea.P106.trial.Sensitive :=
  Plea.P106.trial.change Plea.P106.checked 0 1 rfl
def Plea.P106.intervention : Trial.Variant := ⟨0,[[1,1,5,4,0,0]]⟩
theorem Plea.P106.intervention_rejected : Plea.P106.trial.Disagrees Plea.P106.intervention :=
  Plea.P106.trial.reject Plea.P106.checked Plea.P106.intervention rfl
def Plea.P106.ruleChange : Trial.Variant := ⟨0,[[1,1,5,4,0,0]]⟩
theorem Plea.P106.ruleChange_rejected : Plea.P106.trial.Disagrees Plea.P106.ruleChange :=
  Plea.P106.trial.reject Plea.P106.checked Plea.P106.ruleChange rfl

theorem Plea.P107.sensitive : Plea.P107.trial.Sensitive :=
  Plea.P107.trial.change Plea.P107.checked 0 2 rfl
def Plea.P107.intervention : Trial.Variant := ⟨0,[[1,70,0]]⟩
theorem Plea.P107.intervention_rejected : Plea.P107.trial.Disagrees Plea.P107.intervention :=
  Plea.P107.trial.reject Plea.P107.checked Plea.P107.intervention rfl
def Plea.P107.ruleChange : Trial.Variant := ⟨0,[[1,70,0]]⟩
theorem Plea.P107.ruleChange_rejected : Plea.P107.trial.Disagrees Plea.P107.ruleChange :=
  Plea.P107.trial.reject Plea.P107.checked Plea.P107.ruleChange rfl

theorem Subrogation.P108.sensitive : Subrogation.P108.trial.Sensitive :=
  Subrogation.P108.trial.change Subrogation.P108.checked 0 1 rfl
def Subrogation.P108.intervention : Trial.Variant := ⟨0,[[3650,2,0]]⟩
theorem Subrogation.P108.intervention_rejected : Subrogation.P108.trial.Disagrees Subrogation.P108.intervention :=
  Subrogation.P108.trial.reject Subrogation.P108.checked Subrogation.P108.intervention rfl
def Subrogation.P108.ruleChange : Trial.Variant := ⟨2,[[3650,1,1]]⟩
theorem Subrogation.P108.ruleChange_rejected : Subrogation.P108.trial.Disagrees Subrogation.P108.ruleChange :=
  Subrogation.P108.trial.reject Subrogation.P108.checked Subrogation.P108.ruleChange rfl

theorem Subrogation.P109.sensitive : Subrogation.P109.trial.Sensitive :=
  Subrogation.P109.trial.change Subrogation.P109.checked 5 6 rfl
def Subrogation.P109.intervention : Trial.Variant := ⟨1,[[3650,50,3650]]⟩
theorem Subrogation.P109.intervention_rejected : Subrogation.P109.trial.Disagrees Subrogation.P109.intervention :=
  Subrogation.P109.trial.reject Subrogation.P109.checked Subrogation.P109.intervention rfl
def Subrogation.P109.ruleChange : Trial.Variant := ⟨0,[[3650,3650,3650]]⟩
theorem Subrogation.P109.ruleChange_rejected : Subrogation.P109.trial.Disagrees Subrogation.P109.ruleChange :=
  Subrogation.P109.trial.reject Subrogation.P109.checked Subrogation.P109.ruleChange rfl

theorem Subrogation.P110.sensitive : Subrogation.P110.trial.Sensitive :=
  Subrogation.P110.trial.change Subrogation.P110.checked 1 3 rfl
def Subrogation.P110.intervention : Trial.Variant := ⟨2,[[3600,0,0]]⟩
theorem Subrogation.P110.intervention_rejected : Subrogation.P110.trial.Disagrees Subrogation.P110.intervention :=
  Subrogation.P110.trial.reject Subrogation.P110.checked Subrogation.P110.intervention rfl
def Subrogation.P110.ruleChange : Trial.Variant := ⟨1,[[3600,3605,1]]⟩
theorem Subrogation.P110.ruleChange_rejected : Subrogation.P110.trial.Disagrees Subrogation.P110.ruleChange :=
  Subrogation.P110.trial.reject Subrogation.P110.checked Subrogation.P110.ruleChange rfl

theorem Warning.P111.sensitive : Warning.P111.trial.Sensitive :=
  Warning.P111.trial.change Warning.P111.checked 0 1 rfl
def Warning.P111.intervention : Trial.Variant := ⟨0,[[1500,1500,1,1]]⟩
theorem Warning.P111.intervention_rejected : Warning.P111.trial.Disagrees Warning.P111.intervention :=
  Warning.P111.trial.reject Warning.P111.checked Warning.P111.intervention rfl
def Warning.P111.ruleChange : Trial.Variant := ⟨4,[[2100,1500,1,1]]⟩
theorem Warning.P111.ruleChange_rejected : Warning.P111.trial.Disagrees Warning.P111.ruleChange :=
  Warning.P111.trial.reject Warning.P111.checked Warning.P111.ruleChange rfl

theorem Warning.P112.sensitive : Warning.P112.trial.Sensitive :=
  Warning.P112.trial.change Warning.P112.checked 0 1 rfl
def Warning.P112.intervention : Trial.Variant := ⟨2,[[0,290,290,290,0,0]]⟩
theorem Warning.P112.intervention_rejected : Warning.P112.trial.Disagrees Warning.P112.intervention :=
  Warning.P112.trial.reject Warning.P112.checked Warning.P112.intervention rfl
def Warning.P112.ruleChange : Trial.Variant := ⟨0,[[290,0,0,0,0,0]]⟩
theorem Warning.P112.ruleChange_rejected : Warning.P112.trial.Disagrees Warning.P112.ruleChange :=
  Warning.P112.trial.reject Warning.P112.checked Warning.P112.ruleChange rfl

theorem Discharge.P113.sensitive : Discharge.P113.trial.Sensitive :=
  Discharge.P113.trial.change Discharge.P113.checked 0 2 rfl
def Discharge.P113.intervention : Trial.Variant := ⟨3,[[1400,1400,0]]⟩
theorem Discharge.P113.intervention_rejected : Discharge.P113.trial.Disagrees Discharge.P113.intervention :=
  Discharge.P113.trial.reject Discharge.P113.checked Discharge.P113.intervention rfl
def Discharge.P113.ruleChange : Trial.Variant := ⟨0,[[900,1400,0]]⟩
theorem Discharge.P113.ruleChange_rejected : Discharge.P113.trial.Disagrees Discharge.P113.ruleChange :=
  Discharge.P113.trial.reject Discharge.P113.checked Discharge.P113.ruleChange rfl

theorem Discharge.P114.sensitive : Discharge.P114.trial.Sensitive :=
  Discharge.P114.trial.change Discharge.P114.checked 1 2 rfl
def Discharge.P114.intervention : Trial.Variant := ⟨0,[[150,150,0]]⟩
theorem Discharge.P114.intervention_rejected : Discharge.P114.trial.Disagrees Discharge.P114.intervention :=
  Discharge.P114.trial.reject Discharge.P114.checked Discharge.P114.intervention rfl
def Discharge.P114.ruleChange : Trial.Variant := ⟨4,[[80,100,0]]⟩
theorem Discharge.P114.ruleChange_rejected : Discharge.P114.trial.Disagrees Discharge.P114.ruleChange :=
  Discharge.P114.trial.reject Discharge.P114.checked Discharge.P114.ruleChange rfl

theorem Discharge.P115.sensitive : Discharge.P115.trial.Sensitive :=
  Discharge.P115.trial.change Discharge.P115.checked 0 1 rfl
def Discharge.P115.intervention : Trial.Variant := ⟨3,[[2,1,70]]⟩
theorem Discharge.P115.intervention_rejected : Discharge.P115.trial.Disagrees Discharge.P115.intervention :=
  Discharge.P115.trial.reject Discharge.P115.checked Discharge.P115.intervention rfl
def Discharge.P115.ruleChange : Trial.Variant := ⟨3,[[2,1,70]]⟩
theorem Discharge.P115.ruleChange_rejected : Discharge.P115.trial.Disagrees Discharge.P115.ruleChange :=
  Discharge.P115.trial.reject Discharge.P115.checked Discharge.P115.ruleChange rfl

theorem Expiry.P116.sensitive : Expiry.P116.trial.Sensitive :=
  Expiry.P116.trial.change Expiry.P116.checked 0 1 rfl
def Expiry.P116.intervention : Trial.Variant := ⟨1,[[2,1,70,40]]⟩
theorem Expiry.P116.intervention_rejected : Expiry.P116.trial.Disagrees Expiry.P116.intervention :=
  Expiry.P116.trial.reject Expiry.P116.checked Expiry.P116.intervention rfl
def Expiry.P116.ruleChange : Trial.Variant := ⟨1,[[2,1,70,0]]⟩
theorem Expiry.P116.ruleChange_rejected : Expiry.P116.trial.Disagrees Expiry.P116.ruleChange :=
  Expiry.P116.trial.reject Expiry.P116.checked Expiry.P116.ruleChange rfl

theorem Expiry.P117.sensitive : Expiry.P117.trial.Sensitive :=
  Expiry.P117.trial.change Expiry.P117.checked 0 1 rfl
def Expiry.P117.intervention : Trial.Variant := ⟨5,[[1,0,1]]⟩
theorem Expiry.P117.intervention_rejected : Expiry.P117.trial.Disagrees Expiry.P117.intervention :=
  Expiry.P117.trial.reject Expiry.P117.checked Expiry.P117.intervention rfl
def Expiry.P117.ruleChange : Trial.Variant := ⟨5,[[1,0,1]]⟩
theorem Expiry.P117.ruleChange_rejected : Expiry.P117.trial.Disagrees Expiry.P117.ruleChange :=
  Expiry.P117.trial.reject Expiry.P117.checked Expiry.P117.ruleChange rfl

theorem Expiry.P118.sensitive : Expiry.P118.trial.Sensitive :=
  Expiry.P118.trial.change Expiry.P118.checked 1 2 rfl
def Expiry.P118.intervention : Trial.Variant := ⟨2,[[424,1,0]]⟩
theorem Expiry.P118.intervention_rejected : Expiry.P118.trial.Disagrees Expiry.P118.intervention :=
  Expiry.P118.trial.reject Expiry.P118.checked Expiry.P118.intervention rfl
def Expiry.P118.ruleChange : Trial.Variant := ⟨3,[[366,2,0]]⟩
theorem Expiry.P118.ruleChange_rejected : Expiry.P118.trial.Disagrees Expiry.P118.ruleChange :=
  Expiry.P118.trial.reject Expiry.P118.checked Expiry.P118.ruleChange rfl

theorem Promise.P119.sensitive : Promise.P119.trial.Sensitive :=
  Promise.P119.trial.change Promise.P119.checked 0 1 rfl
def Promise.P119.intervention : Trial.Variant := ⟨0,[[1,300,300]]⟩
theorem Promise.P119.intervention_rejected : Promise.P119.trial.Disagrees Promise.P119.intervention :=
  Promise.P119.trial.reject Promise.P119.checked Promise.P119.intervention rfl
def Promise.P119.ruleChange : Trial.Variant := ⟨0,[[1,300,300]]⟩
theorem Promise.P119.ruleChange_rejected : Promise.P119.trial.Disagrees Promise.P119.ruleChange :=
  Promise.P119.trial.reject Promise.P119.checked Promise.P119.ruleChange rfl

theorem Promise.P120.sensitive : Promise.P120.trial.Sensitive :=
  Promise.P120.trial.change Promise.P120.checked 0 1 rfl
def Promise.P120.intervention : Trial.Variant := ⟨3,[[1,400]]⟩
theorem Promise.P120.intervention_rejected : Promise.P120.trial.Disagrees Promise.P120.intervention :=
  Promise.P120.trial.reject Promise.P120.checked Promise.P120.intervention rfl
def Promise.P120.ruleChange : Trial.Variant := ⟨5,[[1,400]]⟩
theorem Promise.P120.ruleChange_rejected : Promise.P120.trial.Disagrees Promise.P120.ruleChange :=
  Promise.P120.trial.reject Promise.P120.checked Promise.P120.ruleChange rfl

theorem Promise.P121.sensitive : Promise.P121.trial.Sensitive :=
  Promise.P121.trial.change Promise.P121.checked 0 1 rfl
def Promise.P121.intervention : Trial.Variant := ⟨1,[[1,1,290]]⟩
theorem Promise.P121.intervention_rejected : Promise.P121.trial.Disagrees Promise.P121.intervention :=
  Promise.P121.trial.reject Promise.P121.checked Promise.P121.intervention rfl
def Promise.P121.ruleChange : Trial.Variant := ⟨0,[[2,4,0]]⟩
theorem Promise.P121.ruleChange_rejected : Promise.P121.trial.Disagrees Promise.P121.ruleChange :=
  Promise.P121.trial.reject Promise.P121.checked Promise.P121.ruleChange rfl

theorem Promise.P122.sensitive : Promise.P122.trial.Sensitive :=
  Promise.P122.trial.change Promise.P122.checked 0 1 rfl
def Promise.P122.intervention : Trial.Variant := ⟨4,[[1,0,400]]⟩
theorem Promise.P122.intervention_rejected : Promise.P122.trial.Disagrees Promise.P122.intervention :=
  Promise.P122.trial.reject Promise.P122.checked Promise.P122.intervention rfl
def Promise.P122.ruleChange : Trial.Variant := ⟨9,[[1,0,400]]⟩
theorem Promise.P122.ruleChange_rejected : Promise.P122.trial.Disagrees Promise.P122.ruleChange :=
  Promise.P122.trial.reject Promise.P122.checked Promise.P122.ruleChange rfl

theorem Promise.P123.sensitive : Promise.P123.trial.Sensitive :=
  Promise.P123.trial.change Promise.P123.checked 0 1 rfl
def Promise.P123.intervention : Trial.Variant := ⟨1,[[1,1,400]]⟩
theorem Promise.P123.intervention_rejected : Promise.P123.trial.Disagrees Promise.P123.intervention :=
  Promise.P123.trial.reject Promise.P123.checked Promise.P123.intervention rfl
def Promise.P123.ruleChange : Trial.Variant := ⟨5,[[1,1,400]]⟩
theorem Promise.P123.ruleChange_rejected : Promise.P123.trial.Disagrees Promise.P123.ruleChange :=
  Promise.P123.trial.reject Promise.P123.checked Promise.P123.ruleChange rfl

theorem Autonomy.P124.sensitive : Autonomy.P124.trial.Sensitive :=
  Autonomy.P124.trial.change Autonomy.P124.checked 0 5 rfl
def Autonomy.P124.intervention : Trial.Variant := ⟨0,[[0,10,3,15]]⟩
theorem Autonomy.P124.intervention_rejected : Autonomy.P124.trial.Disagrees Autonomy.P124.intervention :=
  Autonomy.P124.trial.reject Autonomy.P124.checked Autonomy.P124.intervention rfl
def Autonomy.P124.ruleChange : Trial.Variant := ⟨5,[[0,0,3,20]]⟩
theorem Autonomy.P124.ruleChange_rejected : Autonomy.P124.trial.Disagrees Autonomy.P124.ruleChange :=
  Autonomy.P124.trial.reject Autonomy.P124.checked Autonomy.P124.ruleChange rfl

theorem Autonomy.P125.sensitive : Autonomy.P125.trial.Sensitive :=
  Autonomy.P125.trial.change Autonomy.P125.checked 0 1 rfl
def Autonomy.P125.intervention : Trial.Variant := ⟨0,[[2,0]]⟩
theorem Autonomy.P125.intervention_rejected : Autonomy.P125.trial.Disagrees Autonomy.P125.intervention :=
  Autonomy.P125.trial.reject Autonomy.P125.checked Autonomy.P125.intervention rfl
def Autonomy.P125.ruleChange : Trial.Variant := ⟨0,[[2,0]]⟩
theorem Autonomy.P125.ruleChange_rejected : Autonomy.P125.trial.Disagrees Autonomy.P125.ruleChange :=
  Autonomy.P125.trial.reject Autonomy.P125.checked Autonomy.P125.ruleChange rfl

theorem Autonomy.P126.sensitive : Autonomy.P126.trial.Sensitive :=
  Autonomy.P126.trial.change Autonomy.P126.checked 0 1 rfl
def Autonomy.P126.intervention : Trial.Variant := ⟨4,[[1,25,375,0]]⟩
theorem Autonomy.P126.intervention_rejected : Autonomy.P126.trial.Disagrees Autonomy.P126.intervention :=
  Autonomy.P126.trial.reject Autonomy.P126.checked Autonomy.P126.intervention rfl
def Autonomy.P126.ruleChange : Trial.Variant := ⟨3,[[1,25,375,0]]⟩
theorem Autonomy.P126.ruleChange_rejected : Autonomy.P126.trial.Disagrees Autonomy.P126.ruleChange :=
  Autonomy.P126.trial.reject Autonomy.P126.checked Autonomy.P126.ruleChange rfl

theorem Revisions.P127.sensitive : Revisions.P127.trial.Sensitive :=
  Revisions.P127.trial.change Revisions.P127.checked 0 1 rfl
def Revisions.P127.intervention : Trial.Variant := ⟨1,[[3,0,0]]⟩
theorem Revisions.P127.intervention_rejected : Revisions.P127.trial.Disagrees Revisions.P127.intervention :=
  Revisions.P127.trial.reject Revisions.P127.checked Revisions.P127.intervention rfl
def Revisions.P127.ruleChange : Trial.Variant := ⟨2,[[3,0,0]]⟩
theorem Revisions.P127.ruleChange_rejected : Revisions.P127.trial.Disagrees Revisions.P127.ruleChange :=
  Revisions.P127.trial.reject Revisions.P127.checked Revisions.P127.ruleChange rfl

theorem Revisions.P128.sensitive : Revisions.P128.trial.Sensitive :=
  Revisions.P128.trial.change Revisions.P128.checked 0 1 rfl
def Revisions.P128.intervention : Trial.Variant := ⟨7,[[3,0]]⟩
theorem Revisions.P128.intervention_rejected : Revisions.P128.trial.Disagrees Revisions.P128.intervention :=
  Revisions.P128.trial.reject Revisions.P128.checked Revisions.P128.intervention rfl
def Revisions.P128.ruleChange : Trial.Variant := ⟨5,[[1,1]]⟩
theorem Revisions.P128.ruleChange_rejected : Revisions.P128.trial.Disagrees Revisions.P128.ruleChange :=
  Revisions.P128.trial.reject Revisions.P128.checked Revisions.P128.ruleChange rfl

theorem Revisions.P129.sensitive : Revisions.P129.trial.Sensitive :=
  Revisions.P129.trial.change Revisions.P129.checked 0 1 rfl
def Revisions.P129.intervention : Trial.Variant := ⟨1,[[0,1,0]]⟩
theorem Revisions.P129.intervention_rejected : Revisions.P129.trial.Disagrees Revisions.P129.intervention :=
  Revisions.P129.trial.reject Revisions.P129.checked Revisions.P129.intervention rfl
def Revisions.P129.ruleChange : Trial.Variant := ⟨1,[[0,1,0]]⟩
theorem Revisions.P129.ruleChange_rejected : Revisions.P129.trial.Disagrees Revisions.P129.ruleChange :=
  Revisions.P129.trial.reject Revisions.P129.checked Revisions.P129.ruleChange rfl

theorem Revisions.P130.sensitive : Revisions.P130.trial.Sensitive :=
  Revisions.P130.trial.change Revisions.P130.checked 0 1 rfl
def Revisions.P130.intervention : Trial.Variant := ⟨1,[[600,600,0]]⟩
theorem Revisions.P130.intervention_rejected : Revisions.P130.trial.Disagrees Revisions.P130.intervention :=
  Revisions.P130.trial.reject Revisions.P130.checked Revisions.P130.intervention rfl
def Revisions.P130.ruleChange : Trial.Variant := ⟨0,[[600,400,100]]⟩
theorem Revisions.P130.ruleChange_rejected : Revisions.P130.trial.Disagrees Revisions.P130.ruleChange :=
  Revisions.P130.trial.reject Revisions.P130.checked Revisions.P130.ruleChange rfl

theorem Pairing.P131.sensitive : Pairing.P131.trial.Sensitive :=
  Pairing.P131.trial.change Pairing.P131.checked 0 1 rfl
def Pairing.P131.intervention : Trial.Variant := ⟨1,[[1,1]]⟩
theorem Pairing.P131.intervention_rejected : Pairing.P131.trial.Disagrees Pairing.P131.intervention :=
  Pairing.P131.trial.reject Pairing.P131.checked Pairing.P131.intervention rfl
def Pairing.P131.ruleChange : Trial.Variant := ⟨3,[[1,1]]⟩
theorem Pairing.P131.ruleChange_rejected : Pairing.P131.trial.Disagrees Pairing.P131.ruleChange :=
  Pairing.P131.trial.reject Pairing.P131.checked Pairing.P131.ruleChange rfl

theorem Pairing.P132.sensitive : Pairing.P132.trial.Sensitive :=
  Pairing.P132.trial.change Pairing.P132.checked 0 1 rfl
def Pairing.P132.intervention : Trial.Variant := ⟨1,[[1,1,1]]⟩
theorem Pairing.P132.intervention_rejected : Pairing.P132.trial.Disagrees Pairing.P132.intervention :=
  Pairing.P132.trial.reject Pairing.P132.checked Pairing.P132.intervention rfl
def Pairing.P132.ruleChange : Trial.Variant := ⟨1,[[1,1,1]]⟩
theorem Pairing.P132.ruleChange_rejected : Pairing.P132.trial.Disagrees Pairing.P132.ruleChange :=
  Pairing.P132.trial.reject Pairing.P132.checked Pairing.P132.ruleChange rfl

theorem Present.P133.sensitive : Present.P133.trial.Sensitive :=
  Present.P133.trial.change Present.P133.checked 0 1 rfl
def Present.P133.intervention : Trial.Variant := ⟨4,[[1,1,400,400]]⟩
theorem Present.P133.intervention_rejected : Present.P133.trial.Disagrees Present.P133.intervention :=
  Present.P133.trial.reject Present.P133.checked Present.P133.intervention rfl
def Present.P133.ruleChange : Trial.Variant := ⟨4,[[1,1,400,400]]⟩
theorem Present.P133.ruleChange_rejected : Present.P133.trial.Disagrees Present.P133.ruleChange :=
  Present.P133.trial.reject Present.P133.checked Present.P133.ruleChange rfl

theorem Present.P134.sensitive : Present.P134.trial.Sensitive :=
  Present.P134.trial.change Present.P134.checked 1 4 rfl
def Present.P134.intervention : Trial.Variant := ⟨0,[[3,0]]⟩
theorem Present.P134.intervention_rejected : Present.P134.trial.Disagrees Present.P134.intervention :=
  Present.P134.trial.reject Present.P134.checked Present.P134.intervention rfl
def Present.P134.ruleChange : Trial.Variant := ⟨0,[[4,0]]⟩
theorem Present.P134.ruleChange_rejected : Present.P134.trial.Disagrees Present.P134.ruleChange :=
  Present.P134.trial.reject Present.P134.checked Present.P134.ruleChange rfl

theorem Present.P135.sensitive : Present.P135.trial.Sensitive :=
  Present.P135.trial.change Present.P135.checked 0 1 rfl
def Present.P135.intervention : Trial.Variant := ⟨1,[[15,1,400]]⟩
theorem Present.P135.intervention_rejected : Present.P135.trial.Disagrees Present.P135.intervention :=
  Present.P135.trial.reject Present.P135.checked Present.P135.intervention rfl
def Present.P135.ruleChange : Trial.Variant := ⟨0,[[15,0,0]]⟩
theorem Present.P135.ruleChange_rejected : Present.P135.trial.Disagrees Present.P135.ruleChange :=
  Present.P135.trial.reject Present.P135.checked Present.P135.ruleChange rfl

theorem Review.P136.sensitive : Review.P136.trial.Sensitive :=
  Review.P136.trial.change Review.P136.checked 3 4 rfl
def Review.P136.intervention : Trial.Variant := ⟨5,[[1,1,1]]⟩
theorem Review.P136.intervention_rejected : Review.P136.trial.Disagrees Review.P136.intervention :=
  Review.P136.trial.reject Review.P136.checked Review.P136.intervention rfl
def Review.P136.ruleChange : Trial.Variant := ⟨2,[[2,1,1]]⟩
theorem Review.P136.ruleChange_rejected : Review.P136.trial.Disagrees Review.P136.ruleChange :=
  Review.P136.trial.reject Review.P136.checked Review.P136.ruleChange rfl

theorem Review.P137.sensitive : Review.P137.trial.Sensitive :=
  Review.P137.trial.change Review.P137.checked 0 1 rfl
def Review.P137.intervention : Trial.Variant := ⟨3,[[1,15,19,1]]⟩
theorem Review.P137.intervention_rejected : Review.P137.trial.Disagrees Review.P137.intervention :=
  Review.P137.trial.reject Review.P137.checked Review.P137.intervention rfl
def Review.P137.ruleChange : Trial.Variant := ⟨6,[[1,15,44,0]]⟩
theorem Review.P137.ruleChange_rejected : Review.P137.trial.Disagrees Review.P137.ruleChange :=
  Review.P137.trial.reject Review.P137.checked Review.P137.ruleChange rfl

theorem Review.P138.sensitive : Review.P138.trial.Sensitive :=
  Review.P138.trial.change Review.P138.checked 0 1 rfl
def Review.P138.intervention : Trial.Variant := ⟨2,[[1,18,18,18]]⟩
theorem Review.P138.intervention_rejected : Review.P138.trial.Disagrees Review.P138.intervention :=
  Review.P138.trial.reject Review.P138.checked Review.P138.intervention rfl
def Review.P138.ruleChange : Trial.Variant := ⟨0,[[1,18,18,18]]⟩
theorem Review.P138.ruleChange_rejected : Review.P138.trial.Disagrees Review.P138.ruleChange :=
  Review.P138.trial.reject Review.P138.checked Review.P138.ruleChange rfl

theorem LossCurve.P139.sensitive : LossCurve.P139.trial.Sensitive :=
  LossCurve.P139.trial.change LossCurve.P139.checked 0 1 rfl
def LossCurve.P139.intervention : Trial.Variant := ⟨2,[[1,45,40,20,15]]⟩
theorem LossCurve.P139.intervention_rejected : LossCurve.P139.trial.Disagrees LossCurve.P139.intervention :=
  LossCurve.P139.trial.reject LossCurve.P139.checked LossCurve.P139.intervention rfl
def LossCurve.P139.ruleChange : Trial.Variant := ⟨2,[[1,45,40,20,15]]⟩
theorem LossCurve.P139.ruleChange_rejected : LossCurve.P139.trial.Disagrees LossCurve.P139.ruleChange :=
  LossCurve.P139.trial.reject LossCurve.P139.checked LossCurve.P139.ruleChange rfl

theorem Suspension.P140.sensitive : Suspension.P140.trial.Sensitive :=
  Suspension.P140.trial.change Suspension.P140.checked 0 1 rfl
def Suspension.P140.intervention : Trial.Variant := ⟨0,[[0,1,0,0]]⟩
theorem Suspension.P140.intervention_rejected : Suspension.P140.trial.Disagrees Suspension.P140.intervention :=
  Suspension.P140.trial.reject Suspension.P140.checked Suspension.P140.intervention rfl
def Suspension.P140.ruleChange : Trial.Variant := ⟨0,[[0,1,0,0]]⟩
theorem Suspension.P140.ruleChange_rejected : Suspension.P140.trial.Disagrees Suspension.P140.ruleChange :=
  Suspension.P140.trial.reject Suspension.P140.checked Suspension.P140.ruleChange rfl

theorem Suspension.P141.sensitive : Suspension.P141.trial.Sensitive :=
  Suspension.P141.trial.change Suspension.P141.checked 0 1 rfl
def Suspension.P141.intervention : Trial.Variant := ⟨3,[[1,2,17]]⟩
theorem Suspension.P141.intervention_rejected : Suspension.P141.trial.Disagrees Suspension.P141.intervention :=
  Suspension.P141.trial.reject Suspension.P141.checked Suspension.P141.intervention rfl
def Suspension.P141.ruleChange : Trial.Variant := ⟨4,[[1,2,17]]⟩
theorem Suspension.P141.ruleChange_rejected : Suspension.P141.trial.Disagrees Suspension.P141.ruleChange :=
  Suspension.P141.trial.reject Suspension.P141.checked Suspension.P141.ruleChange rfl

theorem Suspension.P142.sensitive : Suspension.P142.trial.Sensitive :=
  Suspension.P142.trial.change Suspension.P142.checked 0 2 rfl
def Suspension.P142.intervention : Trial.Variant := ⟨2,[[1,1,1,1]]⟩
theorem Suspension.P142.intervention_rejected : Suspension.P142.trial.Disagrees Suspension.P142.intervention :=
  Suspension.P142.trial.reject Suspension.P142.checked Suspension.P142.intervention rfl
def Suspension.P142.ruleChange : Trial.Variant := ⟨0,[[2,1,1,1]]⟩
theorem Suspension.P142.ruleChange_rejected : Suspension.P142.trial.Disagrees Suspension.P142.ruleChange :=
  Suspension.P142.trial.reject Suspension.P142.checked Suspension.P142.ruleChange rfl

theorem Suspension.P143.sensitive : Suspension.P143.trial.Sensitive :=
  Suspension.P143.trial.change Suspension.P143.checked 0 1 rfl
def Suspension.P143.intervention : Trial.Variant := ⟨4,[[1,3,20]]⟩
theorem Suspension.P143.intervention_rejected : Suspension.P143.trial.Disagrees Suspension.P143.intervention :=
  Suspension.P143.trial.reject Suspension.P143.checked Suspension.P143.intervention rfl
def Suspension.P143.ruleChange : Trial.Variant := ⟨4,[[1,3,20]]⟩
theorem Suspension.P143.ruleChange_rejected : Suspension.P143.trial.Disagrees Suspension.P143.ruleChange :=
  Suspension.P143.trial.reject Suspension.P143.checked Suspension.P143.ruleChange rfl

theorem Suspension.P144.sensitive : Suspension.P144.trial.Sensitive :=
  Suspension.P144.trial.change Suspension.P144.checked 2 4 rfl
def Suspension.P144.intervention : Trial.Variant := ⟨0,[[1,0,0]]⟩
theorem Suspension.P144.intervention_rejected : Suspension.P144.trial.Disagrees Suspension.P144.intervention :=
  Suspension.P144.trial.reject Suspension.P144.checked Suspension.P144.intervention rfl
def Suspension.P144.ruleChange : Trial.Variant := ⟨0,[[1,0,0]]⟩
theorem Suspension.P144.ruleChange_rejected : Suspension.P144.trial.Disagrees Suspension.P144.ruleChange :=
  Suspension.P144.trial.reject Suspension.P144.checked Suspension.P144.ruleChange rfl

theorem Exposure.P145.sensitive : Exposure.P145.trial.Sensitive :=
  Exposure.P145.trial.change Exposure.P145.checked 0 1 rfl
def Exposure.P145.intervention : Trial.Variant := ⟨2,[[210,300,210,0]]⟩
theorem Exposure.P145.intervention_rejected : Exposure.P145.trial.Disagrees Exposure.P145.intervention :=
  Exposure.P145.trial.reject Exposure.P145.checked Exposure.P145.intervention rfl
def Exposure.P145.ruleChange : Trial.Variant := ⟨1,[[210,160,200,10]]⟩
theorem Exposure.P145.ruleChange_rejected : Exposure.P145.trial.Disagrees Exposure.P145.ruleChange :=
  Exposure.P145.trial.reject Exposure.P145.checked Exposure.P145.ruleChange rfl

theorem Exposure.P146.sensitive : Exposure.P146.trial.Sensitive :=
  Exposure.P146.trial.change Exposure.P146.checked 0 1 rfl
def Exposure.P146.intervention : Trial.Variant := ⟨2,[[15,1,10,5]]⟩
theorem Exposure.P146.intervention_rejected : Exposure.P146.trial.Disagrees Exposure.P146.intervention :=
  Exposure.P146.trial.reject Exposure.P146.checked Exposure.P146.intervention rfl
def Exposure.P146.ruleChange : Trial.Variant := ⟨0,[[15,1,15,0]]⟩
theorem Exposure.P146.ruleChange_rejected : Exposure.P146.trial.Disagrees Exposure.P146.ruleChange :=
  Exposure.P146.trial.reject Exposure.P146.checked Exposure.P146.ruleChange rfl

theorem Ending.P147.sensitive : Ending.P147.trial.Sensitive :=
  Ending.P147.trial.change Ending.P147.checked 1 2 rfl
def Ending.P147.intervention : Trial.Variant := ⟨5,[[1,1,0,1,0]]⟩
theorem Ending.P147.intervention_rejected : Ending.P147.trial.Disagrees Ending.P147.intervention :=
  Ending.P147.trial.reject Ending.P147.checked Ending.P147.intervention rfl
def Ending.P147.ruleChange : Trial.Variant := ⟨1,[[1,1,0,1,0]]⟩
theorem Ending.P147.ruleChange_rejected : Ending.P147.trial.Disagrees Ending.P147.ruleChange :=
  Ending.P147.trial.reject Ending.P147.checked Ending.P147.ruleChange rfl

theorem Ending.P148.sensitive : Ending.P148.trial.Sensitive :=
  Ending.P148.trial.change Ending.P148.checked 0 1 rfl
def Ending.P148.intervention : Trial.Variant := ⟨1,[[0,1,0,1]]⟩
theorem Ending.P148.intervention_rejected : Ending.P148.trial.Disagrees Ending.P148.intervention :=
  Ending.P148.trial.reject Ending.P148.checked Ending.P148.intervention rfl
def Ending.P148.ruleChange : Trial.Variant := ⟨1,[[0,1,0,1]]⟩
theorem Ending.P148.ruleChange_rejected : Ending.P148.trial.Disagrees Ending.P148.ruleChange :=
  Ending.P148.trial.reject Ending.P148.checked Ending.P148.ruleChange rfl

theorem Ending.P149.sensitive : Ending.P149.trial.Sensitive :=
  Ending.P149.trial.change Ending.P149.checked 0 1 rfl
def Ending.P149.intervention : Trial.Variant := ⟨1,[[1,1,0]]⟩
theorem Ending.P149.intervention_rejected : Ending.P149.trial.Disagrees Ending.P149.intervention :=
  Ending.P149.trial.reject Ending.P149.checked Ending.P149.intervention rfl
def Ending.P149.ruleChange : Trial.Variant := ⟨1,[[1,1,0]]⟩
theorem Ending.P149.ruleChange_rejected : Ending.P149.trial.Disagrees Ending.P149.ruleChange :=
  Ending.P149.trial.reject Ending.P149.checked Ending.P149.ruleChange rfl

theorem Exposure.P150.sensitive : Exposure.P150.trial.Sensitive :=
  Exposure.P150.trial.change Exposure.P150.checked 0 1 rfl
def Exposure.P150.intervention : Trial.Variant := ⟨0,[[90,15,25,130,0]]⟩
theorem Exposure.P150.intervention_rejected : Exposure.P150.trial.Disagrees Exposure.P150.intervention :=
  Exposure.P150.trial.reject Exposure.P150.checked Exposure.P150.intervention rfl
def Exposure.P150.ruleChange : Trial.Variant := ⟨0,[[90,15,25,130,0]]⟩
theorem Exposure.P150.ruleChange_rejected : Exposure.P150.trial.Disagrees Exposure.P150.ruleChange :=
  Exposure.P150.trial.reject Exposure.P150.checked Exposure.P150.ruleChange rfl

theorem Exposure.P151.sensitive : Exposure.P151.trial.Sensitive :=
  Exposure.P151.trial.change Exposure.P151.checked 0 1 rfl
def Exposure.P151.intervention : Trial.Variant := ⟨0,[[90,0,90,40]]⟩
theorem Exposure.P151.intervention_rejected : Exposure.P151.trial.Disagrees Exposure.P151.intervention :=
  Exposure.P151.trial.reject Exposure.P151.checked Exposure.P151.intervention rfl
def Exposure.P151.ruleChange : Trial.Variant := ⟨2,[[90,70,160,0]]⟩
theorem Exposure.P151.ruleChange_rejected : Exposure.P151.trial.Disagrees Exposure.P151.ruleChange :=
  Exposure.P151.trial.reject Exposure.P151.checked Exposure.P151.ruleChange rfl

theorem Earnest.P152.sensitive : Earnest.P152.trial.Sensitive :=
  Earnest.P152.trial.change Earnest.P152.checked 0 3 rfl
def Earnest.P152.intervention : Trial.Variant := ⟨0,[[2,1,50]]⟩
theorem Earnest.P152.intervention_rejected : Earnest.P152.trial.Disagrees Earnest.P152.intervention :=
  Earnest.P152.trial.reject Earnest.P152.checked Earnest.P152.intervention rfl
def Earnest.P152.ruleChange : Trial.Variant := ⟨1,[[1,0,0]]⟩
theorem Earnest.P152.ruleChange_rejected : Earnest.P152.trial.Disagrees Earnest.P152.ruleChange :=
  Earnest.P152.trial.reject Earnest.P152.checked Earnest.P152.ruleChange rfl

theorem Earnest.P153.sensitive : Earnest.P153.trial.Sensitive :=
  Earnest.P153.trial.change Earnest.P153.checked 1 2 rfl
def Earnest.P153.intervention : Trial.Variant := ⟨1,[[1,2,0]]⟩
theorem Earnest.P153.intervention_rejected : Earnest.P153.trial.Disagrees Earnest.P153.intervention :=
  Earnest.P153.trial.reject Earnest.P153.checked Earnest.P153.intervention rfl
def Earnest.P153.ruleChange : Trial.Variant := ⟨1,[[1,1,0]]⟩
theorem Earnest.P153.ruleChange_rejected : Earnest.P153.trial.Disagrees Earnest.P153.ruleChange :=
  Earnest.P153.trial.reject Earnest.P153.checked Earnest.P153.ruleChange rfl

theorem Earnest.P154.sensitive : Earnest.P154.trial.Sensitive :=
  Earnest.P154.trial.change Earnest.P154.checked 0 1 rfl
def Earnest.P154.intervention : Trial.Variant := ⟨0,[[2,50,50]]⟩
theorem Earnest.P154.intervention_rejected : Earnest.P154.trial.Disagrees Earnest.P154.intervention :=
  Earnest.P154.trial.reject Earnest.P154.checked Earnest.P154.intervention rfl
def Earnest.P154.ruleChange : Trial.Variant := ⟨0,[[2,50,50]]⟩
theorem Earnest.P154.ruleChange_rejected : Earnest.P154.trial.Disagrees Earnest.P154.ruleChange :=
  Earnest.P154.trial.reject Earnest.P154.checked Earnest.P154.ruleChange rfl

theorem Earnest.P155.sensitive : Earnest.P155.trial.Sensitive :=
  Earnest.P155.trial.change Earnest.P155.checked 0 1 rfl
def Earnest.P155.intervention : Trial.Variant := ⟨2,[[2,2,1]]⟩
theorem Earnest.P155.intervention_rejected : Earnest.P155.trial.Disagrees Earnest.P155.intervention :=
  Earnest.P155.trial.reject Earnest.P155.checked Earnest.P155.intervention rfl
def Earnest.P155.ruleChange : Trial.Variant := ⟨3,[[2,2,1]]⟩
theorem Earnest.P155.ruleChange_rejected : Earnest.P155.trial.Disagrees Earnest.P155.ruleChange :=
  Earnest.P155.trial.reject Earnest.P155.checked Earnest.P155.ruleChange rfl

theorem Double.P156.sensitive : Double.P156.trial.Sensitive :=
  Double.P156.trial.change Double.P156.checked 0 2 rfl
def Double.P156.intervention : Trial.Variant := ⟨2,[[1,50,0,0,0]]⟩
theorem Double.P156.intervention_rejected : Double.P156.trial.Disagrees Double.P156.intervention :=
  Double.P156.trial.reject Double.P156.checked Double.P156.intervention rfl
def Double.P156.ruleChange : Trial.Variant := ⟨5,[[1,50,0,0,0]]⟩
theorem Double.P156.ruleChange_rejected : Double.P156.trial.Disagrees Double.P156.ruleChange :=
  Double.P156.trial.reject Double.P156.checked Double.P156.ruleChange rfl

theorem Double.P157.sensitive : Double.P157.trial.Sensitive :=
  Double.P157.trial.change Double.P157.checked 0 1 rfl
def Double.P157.intervention : Trial.Variant := ⟨2,[[25,25,0,1,30,55]]⟩
theorem Double.P157.intervention_rejected : Double.P157.trial.Disagrees Double.P157.intervention :=
  Double.P157.trial.reject Double.P157.checked Double.P157.intervention rfl
def Double.P157.ruleChange : Trial.Variant := ⟨0,[[25,25,0,1,55,80]]⟩
theorem Double.P157.ruleChange_rejected : Double.P157.trial.Disagrees Double.P157.ruleChange :=
  Double.P157.trial.reject Double.P157.checked Double.P157.ruleChange rfl

theorem Reserve.P158.sensitive : Reserve.P158.trial.Sensitive :=
  Reserve.P158.trial.change Reserve.P158.checked 0 2 rfl
def Reserve.P158.intervention : Trial.Variant := ⟨3,[[0,8,0,2]]⟩
theorem Reserve.P158.intervention_rejected : Reserve.P158.trial.Disagrees Reserve.P158.intervention :=
  Reserve.P158.trial.reject Reserve.P158.checked Reserve.P158.intervention rfl
def Reserve.P158.ruleChange : Trial.Variant := ⟨3,[[0,8,0,2]]⟩
theorem Reserve.P158.ruleChange_rejected : Reserve.P158.trial.Disagrees Reserve.P158.ruleChange :=
  Reserve.P158.trial.reject Reserve.P158.checked Reserve.P158.ruleChange rfl

theorem Reserve.P159.sensitive : Reserve.P159.trial.Sensitive :=
  Reserve.P159.trial.change Reserve.P159.checked 0 2 rfl
def Reserve.P159.intervention : Trial.Variant := ⟨2,[[10,0,0,0,0]]⟩
theorem Reserve.P159.intervention_rejected : Reserve.P159.trial.Disagrees Reserve.P159.intervention :=
  Reserve.P159.trial.reject Reserve.P159.checked Reserve.P159.intervention rfl
def Reserve.P159.ruleChange : Trial.Variant := ⟨0,[[2,0,0,8,1]]⟩
theorem Reserve.P159.ruleChange_rejected : Reserve.P159.trial.Disagrees Reserve.P159.ruleChange :=
  Reserve.P159.trial.reject Reserve.P159.checked Reserve.P159.ruleChange rfl

theorem Reserve.P160.sensitive : Reserve.P160.trial.Sensitive :=
  Reserve.P160.trial.change Reserve.P160.checked 0 1 rfl
def Reserve.P160.intervention : Trial.Variant := ⟨0,[[6,4,4,6,1,0,6]]⟩
theorem Reserve.P160.intervention_rejected : Reserve.P160.trial.Disagrees Reserve.P160.intervention :=
  Reserve.P160.trial.reject Reserve.P160.checked Reserve.P160.intervention rfl
def Reserve.P160.ruleChange : Trial.Variant := ⟨0,[[10,0,8,2,0,0,10]]⟩
theorem Reserve.P160.ruleChange_rejected : Reserve.P160.trial.Disagrees Reserve.P160.ruleChange :=
  Reserve.P160.trial.reject Reserve.P160.checked Reserve.P160.ruleChange rfl

theorem Reserve.P161.sensitive : Reserve.P161.trial.Sensitive :=
  Reserve.P161.trial.change Reserve.P161.checked 0 1 rfl
def Reserve.P161.intervention : Trial.Variant := ⟨0,[[2,0,2,0]]⟩
theorem Reserve.P161.intervention_rejected : Reserve.P161.trial.Disagrees Reserve.P161.intervention :=
  Reserve.P161.trial.reject Reserve.P161.checked Reserve.P161.intervention rfl
def Reserve.P161.ruleChange : Trial.Variant := ⟨2,[[0,0,0,0]]⟩
theorem Reserve.P161.ruleChange_rejected : Reserve.P161.trial.Disagrees Reserve.P161.ruleChange :=
  Reserve.P161.trial.reject Reserve.P161.checked Reserve.P161.ruleChange rfl

theorem Reserve.P162.sensitive : Reserve.P162.trial.Sensitive :=
  Reserve.P162.trial.change Reserve.P162.checked 0 1 rfl
def Reserve.P162.intervention : Trial.Variant := ⟨1,[[1,8,2,0]]⟩
theorem Reserve.P162.intervention_rejected : Reserve.P162.trial.Disagrees Reserve.P162.intervention :=
  Reserve.P162.trial.reject Reserve.P162.checked Reserve.P162.intervention rfl
def Reserve.P162.ruleChange : Trial.Variant := ⟨1,[[1,8,2,0]]⟩
theorem Reserve.P162.ruleChange_rejected : Reserve.P162.trial.Disagrees Reserve.P162.ruleChange :=
  Reserve.P162.trial.reject Reserve.P162.checked Reserve.P162.ruleChange rfl

theorem Title.P163.sensitive : Title.P163.trial.Sensitive :=
  Title.P163.trial.change Title.P163.checked 0 1 rfl
def Title.P163.intervention : Trial.Variant := ⟨1,[[3,3,70,1]]⟩
theorem Title.P163.intervention_rejected : Title.P163.trial.Disagrees Title.P163.intervention :=
  Title.P163.trial.reject Title.P163.checked Title.P163.intervention rfl
def Title.P163.ruleChange : Trial.Variant := ⟨2,[[6,3,70,0]]⟩
theorem Title.P163.ruleChange_rejected : Title.P163.trial.Disagrees Title.P163.ruleChange :=
  Title.P163.trial.reject Title.P163.checked Title.P163.ruleChange rfl

theorem Title.P164.sensitive : Title.P164.trial.Sensitive :=
  Title.P164.trial.change Title.P164.checked 0 1 rfl
def Title.P164.intervention : Trial.Variant := ⟨0,[[3,100,1,0]]⟩
theorem Title.P164.intervention_rejected : Title.P164.trial.Disagrees Title.P164.intervention :=
  Title.P164.trial.reject Title.P164.checked Title.P164.intervention rfl
def Title.P164.ruleChange : Trial.Variant := ⟨4,[[6,100,0,0]]⟩
theorem Title.P164.ruleChange_rejected : Title.P164.trial.Disagrees Title.P164.ruleChange :=
  Title.P164.trial.reject Title.P164.checked Title.P164.ruleChange rfl

theorem Title.P165.sensitive : Title.P165.trial.Sensitive :=
  Title.P165.trial.change Title.P165.checked 3 6 rfl
def Title.P165.intervention : Trial.Variant := ⟨0,[[2,0,3,10000]]⟩
theorem Title.P165.intervention_rejected : Title.P165.trial.Disagrees Title.P165.intervention :=
  Title.P165.trial.reject Title.P165.checked Title.P165.intervention rfl
def Title.P165.ruleChange : Trial.Variant := ⟨0,[[2,0,3,10000]]⟩
theorem Title.P165.ruleChange_rejected : Title.P165.trial.Disagrees Title.P165.ruleChange :=
  Title.P165.trial.reject Title.P165.checked Title.P165.ruleChange rfl

theorem Title.P166.sensitive : Title.P166.trial.Sensitive :=
  Title.P166.trial.change Title.P166.checked 0 2 rfl
def Title.P166.intervention : Trial.Variant := ⟨0,[[1,45,45,0,0]]⟩
theorem Title.P166.intervention_rejected : Title.P166.trial.Disagrees Title.P166.intervention :=
  Title.P166.trial.reject Title.P166.checked Title.P166.intervention rfl
def Title.P166.ruleChange : Trial.Variant := ⟨0,[[1,45,75,0,0]]⟩
theorem Title.P166.ruleChange_rejected : Title.P166.trial.Disagrees Title.P166.ruleChange :=
  Title.P166.trial.reject Title.P166.checked Title.P166.ruleChange rfl

theorem Portion.P167.sensitive : Portion.P167.trial.Sensitive :=
  Portion.P167.trial.change Portion.P167.checked 0 1 rfl
def Portion.P167.intervention : Trial.Variant := ⟨2,[[1,6,80]]⟩
theorem Portion.P167.intervention_rejected : Portion.P167.trial.Disagrees Portion.P167.intervention :=
  Portion.P167.trial.reject Portion.P167.checked Portion.P167.intervention rfl
def Portion.P167.ruleChange : Trial.Variant := ⟨2,[[1,6,80]]⟩
theorem Portion.P167.ruleChange_rejected : Portion.P167.trial.Disagrees Portion.P167.ruleChange :=
  Portion.P167.trial.reject Portion.P167.checked Portion.P167.ruleChange rfl

theorem Portion.P168.sensitive : Portion.P168.trial.Sensitive :=
  Portion.P168.trial.change Portion.P168.checked 0 1 rfl
def Portion.P168.intervention : Trial.Variant := ⟨0,[[1,6,30,50,20]]⟩
theorem Portion.P168.intervention_rejected : Portion.P168.trial.Disagrees Portion.P168.intervention :=
  Portion.P168.trial.reject Portion.P168.checked Portion.P168.intervention rfl
def Portion.P168.ruleChange : Trial.Variant := ⟨7,[[0,3,80,0,20]]⟩
theorem Portion.P168.ruleChange_rejected : Portion.P168.trial.Disagrees Portion.P168.ruleChange :=
  Portion.P168.trial.reject Portion.P168.checked Portion.P168.ruleChange rfl

theorem Portion.P169.sensitive : Portion.P169.trial.Sensitive :=
  Portion.P169.trial.change Portion.P169.checked 0 1 rfl
def Portion.P169.intervention : Trial.Variant := ⟨1,[[1,3,7,10]]⟩
theorem Portion.P169.intervention_rejected : Portion.P169.trial.Disagrees Portion.P169.intervention :=
  Portion.P169.trial.reject Portion.P169.checked Portion.P169.intervention rfl
def Portion.P169.ruleChange : Trial.Variant := ⟨1,[[1,3,7,10]]⟩
theorem Portion.P169.ruleChange_rejected : Portion.P169.trial.Disagrees Portion.P169.ruleChange :=
  Portion.P169.trial.reject Portion.P169.checked Portion.P169.ruleChange rfl

theorem Portion.P170.sensitive : Portion.P170.trial.Sensitive :=
  Portion.P170.trial.change Portion.P170.checked 0 1 rfl
def Portion.P170.intervention : Trial.Variant := ⟨6,[[1,4,8]]⟩
theorem Portion.P170.intervention_rejected : Portion.P170.trial.Disagrees Portion.P170.intervention :=
  Portion.P170.trial.reject Portion.P170.checked Portion.P170.intervention rfl
def Portion.P170.ruleChange : Trial.Variant := ⟨5,[[4,0,0]]⟩
theorem Portion.P170.ruleChange_rejected : Portion.P170.trial.Disagrees Portion.P170.ruleChange :=
  Portion.P170.trial.reject Portion.P170.checked Portion.P170.ruleChange rfl

theorem Transfer.P171.sensitive : Transfer.P171.trial.Sensitive :=
  Transfer.P171.trial.change Transfer.P171.checked 0 1 rfl
def Transfer.P171.intervention : Trial.Variant := ⟨0,[[1,60,0,30,60,50,90,0,0]]⟩
theorem Transfer.P171.intervention_rejected : Transfer.P171.trial.Disagrees Transfer.P171.intervention :=
  Transfer.P171.trial.reject Transfer.P171.checked Transfer.P171.intervention rfl
def Transfer.P171.ruleChange : Trial.Variant := ⟨0,[[1,60,0,30,60,50,90,0,0]]⟩
theorem Transfer.P171.ruleChange_rejected : Transfer.P171.trial.Disagrees Transfer.P171.ruleChange :=
  Transfer.P171.trial.reject Transfer.P171.checked Transfer.P171.ruleChange rfl

theorem Letters.P172.sensitive : Letters.P172.trial.Sensitive :=
  Letters.P172.trial.change Letters.P172.checked 0 1 rfl
def Letters.P172.intervention : Trial.Variant := ⟨0,[[3,1,0,2]]⟩
theorem Letters.P172.intervention_rejected : Letters.P172.trial.Disagrees Letters.P172.intervention :=
  Letters.P172.trial.reject Letters.P172.checked Letters.P172.intervention rfl
def Letters.P172.ruleChange : Trial.Variant := ⟨4,[[3,1,1,2]]⟩
theorem Letters.P172.ruleChange_rejected : Letters.P172.trial.Disagrees Letters.P172.ruleChange :=
  Letters.P172.trial.reject Letters.P172.checked Letters.P172.ruleChange rfl

theorem Letters.P173.sensitive : Letters.P173.trial.Sensitive :=
  Letters.P173.trial.change Letters.P173.checked 0 1 rfl
def Letters.P173.intervention : Trial.Variant := ⟨2,[[8000,0,1,0,0]]⟩
theorem Letters.P173.intervention_rejected : Letters.P173.trial.Disagrees Letters.P173.intervention :=
  Letters.P173.trial.reject Letters.P173.checked Letters.P173.intervention rfl
def Letters.P173.ruleChange : Trial.Variant := ⟨3,[[8000,0,1,0,0]]⟩
theorem Letters.P173.ruleChange_rejected : Letters.P173.trial.Disagrees Letters.P173.ruleChange :=
  Letters.P173.trial.reject Letters.P173.checked Letters.P173.ruleChange rfl

theorem Letters.P174.sensitive : Letters.P174.trial.Sensitive :=
  Letters.P174.trial.change Letters.P174.checked 0 1 rfl
def Letters.P174.intervention : Trial.Variant := ⟨1,[[1,1,1,8]]⟩
theorem Letters.P174.intervention_rejected : Letters.P174.trial.Disagrees Letters.P174.intervention :=
  Letters.P174.trial.reject Letters.P174.checked Letters.P174.intervention rfl
def Letters.P174.ruleChange : Trial.Variant := ⟨0,[[0,0,0,8]]⟩
theorem Letters.P174.ruleChange_rejected : Letters.P174.trial.Disagrees Letters.P174.ruleChange :=
  Letters.P174.trial.reject Letters.P174.checked Letters.P174.ruleChange rfl

theorem Insurance.P175.sensitive : Insurance.P175.trial.Sensitive :=
  Insurance.P175.trial.change Insurance.P175.checked 0 1 rfl
def Insurance.P175.intervention : Trial.Variant := ⟨0,[[0,0,80,20]]⟩
theorem Insurance.P175.intervention_rejected : Insurance.P175.trial.Disagrees Insurance.P175.intervention :=
  Insurance.P175.trial.reject Insurance.P175.checked Insurance.P175.intervention rfl
def Insurance.P175.ruleChange : Trial.Variant := ⟨0,[[0,0,80,20]]⟩
theorem Insurance.P175.ruleChange_rejected : Insurance.P175.trial.Disagrees Insurance.P175.ruleChange :=
  Insurance.P175.trial.reject Insurance.P175.checked Insurance.P175.ruleChange rfl

theorem Insurance.P176.sensitive : Insurance.P176.trial.Sensitive :=
  Insurance.P176.trial.change Insurance.P176.checked 2 3 rfl
def Insurance.P176.intervention : Trial.Variant := ⟨5,[[0,0,0,1,20,80,0]]⟩
theorem Insurance.P176.intervention_rejected : Insurance.P176.trial.Disagrees Insurance.P176.intervention :=
  Insurance.P176.trial.reject Insurance.P176.checked Insurance.P176.intervention rfl
def Insurance.P176.ruleChange : Trial.Variant := ⟨2,[[2,0,0,1,20,80,0]]⟩
theorem Insurance.P176.ruleChange_rejected : Insurance.P176.trial.Disagrees Insurance.P176.ruleChange :=
  Insurance.P176.trial.reject Insurance.P176.checked Insurance.P176.ruleChange rfl

theorem Transfer.P177.sensitive : Transfer.P177.trial.Sensitive :=
  Transfer.P177.trial.change Transfer.P177.checked 1 3 rfl
def Transfer.P177.intervention : Trial.Variant := ⟨0,[[1,60,40,30,20,10,50,1,2]]⟩
theorem Transfer.P177.intervention_rejected : Transfer.P177.trial.Disagrees Transfer.P177.intervention :=
  Transfer.P177.trial.reject Transfer.P177.checked Transfer.P177.intervention rfl
def Transfer.P177.ruleChange : Trial.Variant := ⟨0,[[1,60,40,30,20,10,50,1,2]]⟩
theorem Transfer.P177.ruleChange_rejected : Transfer.P177.trial.Disagrees Transfer.P177.ruleChange :=
  Transfer.P177.trial.reject Transfer.P177.checked Transfer.P177.ruleChange rfl

theorem Assents.P178.sensitive : Assents.P178.trial.Sensitive :=
  Assents.P178.trial.change Assents.P178.checked 0 1 rfl
def Assents.P178.intervention : Trial.Variant := ⟨1,[[1,1,0,2,6]]⟩
theorem Assents.P178.intervention_rejected : Assents.P178.trial.Disagrees Assents.P178.intervention :=
  Assents.P178.trial.reject Assents.P178.checked Assents.P178.intervention rfl
def Assents.P178.ruleChange : Trial.Variant := ⟨0,[[0,0,0,1,6]]⟩
theorem Assents.P178.ruleChange_rejected : Assents.P178.trial.Disagrees Assents.P178.ruleChange :=
  Assents.P178.trial.reject Assents.P178.checked Assents.P178.ruleChange rfl

theorem Assents.P179.sensitive : Assents.P179.trial.Sensitive :=
  Assents.P179.trial.change Assents.P179.checked 2 3 rfl
def Assents.P179.intervention : Trial.Variant := ⟨0,[[1,5,6,100]]⟩
theorem Assents.P179.intervention_rejected : Assents.P179.trial.Disagrees Assents.P179.intervention :=
  Assents.P179.trial.reject Assents.P179.checked Assents.P179.intervention rfl
def Assents.P179.ruleChange : Trial.Variant := ⟨0,[[1,5,6,100]]⟩
theorem Assents.P179.ruleChange_rejected : Assents.P179.trial.Disagrees Assents.P179.ruleChange :=
  Assents.P179.trial.reject Assents.P179.checked Assents.P179.ruleChange rfl

theorem Assents.P180.sensitive : Assents.P180.trial.Sensitive :=
  Assents.P180.trial.change Assents.P180.checked 0 3 rfl
def Assents.P180.intervention : Trial.Variant := ⟨2,[[5,1,3,6]]⟩
theorem Assents.P180.intervention_rejected : Assents.P180.trial.Disagrees Assents.P180.intervention :=
  Assents.P180.trial.reject Assents.P180.checked Assents.P180.intervention rfl
def Assents.P180.ruleChange : Trial.Variant := ⟨7,[[5,1,3,6]]⟩
theorem Assents.P180.ruleChange_rejected : Assents.P180.trial.Disagrees Assents.P180.ruleChange :=
  Assents.P180.trial.reject Assents.P180.checked Assents.P180.ruleChange rfl

theorem Assents.P181.sensitive : Assents.P181.trial.Sensitive :=
  Assents.P181.trial.change Assents.P181.checked 0 1 rfl
def Assents.P181.intervention : Trial.Variant := ⟨0,[[1,0,0,0,1,6]]⟩
theorem Assents.P181.intervention_rejected : Assents.P181.trial.Disagrees Assents.P181.intervention :=
  Assents.P181.trial.reject Assents.P181.checked Assents.P181.intervention rfl
def Assents.P181.ruleChange : Trial.Variant := ⟨1,[[1,1,0,1,2,6]]⟩
theorem Assents.P181.ruleChange_rejected : Assents.P181.trial.Disagrees Assents.P181.ruleChange :=
  Assents.P181.trial.reject Assents.P181.checked Assents.P181.ruleChange rfl

theorem Future.P182.sensitive : Future.P182.trial.Sensitive :=
  Future.P182.trial.change Future.P182.checked 0 3 rfl
def Future.P182.intervention : Trial.Variant := ⟨1,[[1,6,100,7]]⟩
theorem Future.P182.intervention_rejected : Future.P182.trial.Disagrees Future.P182.intervention :=
  Future.P182.trial.reject Future.P182.checked Future.P182.intervention rfl
def Future.P182.ruleChange : Trial.Variant := ⟨1,[[1,6,100,7]]⟩
theorem Future.P182.ruleChange_rejected : Future.P182.trial.Disagrees Future.P182.ruleChange :=
  Future.P182.trial.reject Future.P182.checked Future.P182.ruleChange rfl

theorem Future.P183.sensitive : Future.P183.trial.Sensitive :=
  Future.P183.trial.change Future.P183.checked 0 3 rfl
def Future.P183.intervention : Trial.Variant := ⟨3,[[9,5,80,2]]⟩
theorem Future.P183.intervention_rejected : Future.P183.trial.Disagrees Future.P183.intervention :=
  Future.P183.trial.reject Future.P183.checked Future.P183.intervention rfl
def Future.P183.ruleChange : Trial.Variant := ⟨0,[[6,0,80,1]]⟩
theorem Future.P183.ruleChange_rejected : Future.P183.trial.Disagrees Future.P183.ruleChange :=
  Future.P183.trial.reject Future.P183.checked Future.P183.ruleChange rfl

theorem Formal.P184.sensitive : Formal.P184.trial.Sensitive :=
  Formal.P184.trial.change Formal.P184.checked 0 1 rfl
def Formal.P184.intervention : Trial.Variant := ⟨0,[[1,1,1,6]]⟩
theorem Formal.P184.intervention_rejected : Formal.P184.trial.Disagrees Formal.P184.intervention :=
  Formal.P184.trial.reject Formal.P184.checked Formal.P184.intervention rfl
def Formal.P184.ruleChange : Trial.Variant := ⟨0,[[1,1,1,6]]⟩
theorem Formal.P184.ruleChange_rejected : Formal.P184.trial.Disagrees Formal.P184.ruleChange :=
  Formal.P184.trial.reject Formal.P184.checked Formal.P184.ruleChange rfl

theorem Formal.P185.sensitive : Formal.P185.trial.Sensitive :=
  Formal.P185.trial.change Formal.P185.checked 0 1 rfl
def Formal.P185.intervention : Trial.Variant := ⟨3,[[6,1,1]]⟩
theorem Formal.P185.intervention_rejected : Formal.P185.trial.Disagrees Formal.P185.intervention :=
  Formal.P185.trial.reject Formal.P185.checked Formal.P185.intervention rfl
def Formal.P185.ruleChange : Trial.Variant := ⟨2,[[6,1,1]]⟩
theorem Formal.P185.ruleChange_rejected : Formal.P185.trial.Disagrees Formal.P185.ruleChange :=
  Formal.P185.trial.reject Formal.P185.checked Formal.P185.ruleChange rfl

theorem Trading.P186.sensitive : Trading.P186.trial.Sensitive :=
  Trading.P186.trial.change Trading.P186.checked 0 2 rfl
def Trading.P186.intervention : Trial.Variant := ⟨4,[[7000,0,0,10000,0]]⟩
theorem Trading.P186.intervention_rejected : Trading.P186.trial.Disagrees Trading.P186.intervention :=
  Trading.P186.trial.reject Trading.P186.checked Trading.P186.intervention rfl
def Trading.P186.ruleChange : Trial.Variant := ⟨0,[[7000,7000,0,10000,0]]⟩
theorem Trading.P186.ruleChange_rejected : Trading.P186.trial.Disagrees Trading.P186.ruleChange :=
  Trading.P186.trial.reject Trading.P186.checked Trading.P186.ruleChange rfl

theorem Trading.P187.sensitive : Trading.P187.trial.Sensitive :=
  Trading.P187.trial.change Trading.P187.checked 0 1 rfl
def Trading.P187.intervention : Trial.Variant := ⟨0,[[0,10000,0,4000]]⟩
theorem Trading.P187.intervention_rejected : Trading.P187.trial.Disagrees Trading.P187.intervention :=
  Trading.P187.trial.reject Trading.P187.checked Trading.P187.intervention rfl
def Trading.P187.ruleChange : Trial.Variant := ⟨1,[[1,10000,0,4000]]⟩
theorem Trading.P187.ruleChange_rejected : Trading.P187.trial.Disagrees Trading.P187.ruleChange :=
  Trading.P187.trial.reject Trading.P187.checked Trading.P187.ruleChange rfl

theorem Trading.P188.sensitive : Trading.P188.trial.Sensitive :=
  Trading.P188.trial.change Trading.P188.checked 1 2 rfl
def Trading.P188.intervention : Trial.Variant := ⟨4,[[1700,1700,1800,5000,1]]⟩
theorem Trading.P188.intervention_rejected : Trading.P188.trial.Disagrees Trading.P188.intervention :=
  Trading.P188.trial.reject Trading.P188.checked Trading.P188.intervention rfl
def Trading.P188.ruleChange : Trial.Variant := ⟨5,[[1200,1700,1800,5000,0]]⟩
theorem Trading.P188.ruleChange_rejected : Trading.P188.trial.Disagrees Trading.P188.ruleChange :=
  Trading.P188.trial.reject Trading.P188.checked Trading.P188.ruleChange rfl

theorem Seller.P189.sensitive : Seller.P189.trial.Sensitive :=
  Seller.P189.trial.change Seller.P189.checked 0 2 rfl
def Seller.P189.intervention : Trial.Variant := ⟨1,[[0,0,0,0,9000]]⟩
theorem Seller.P189.intervention_rejected : Seller.P189.trial.Disagrees Seller.P189.intervention :=
  Seller.P189.trial.reject Seller.P189.checked Seller.P189.intervention rfl
def Seller.P189.ruleChange : Trial.Variant := ⟨0,[[0,0,0,0,9000]]⟩
theorem Seller.P189.ruleChange_rejected : Seller.P189.trial.Disagrees Seller.P189.ruleChange :=
  Seller.P189.trial.reject Seller.P189.checked Seller.P189.ruleChange rfl

theorem Seller.P190.sensitive : Seller.P190.trial.Sensitive :=
  Seller.P190.trial.change Seller.P190.checked 0 1 rfl
def Seller.P190.intervention : Trial.Variant := ⟨0,[[1,0,0,0]]⟩
theorem Seller.P190.intervention_rejected : Seller.P190.trial.Disagrees Seller.P190.intervention :=
  Seller.P190.trial.reject Seller.P190.checked Seller.P190.intervention rfl
def Seller.P190.ruleChange : Trial.Variant := ⟨1,[[1,0,1,0]]⟩
theorem Seller.P190.ruleChange_rejected : Seller.P190.trial.Disagrees Seller.P190.ruleChange :=
  Seller.P190.trial.reject Seller.P190.checked Seller.P190.ruleChange rfl

theorem Seller.P191.sensitive : Seller.P191.trial.Sensitive :=
  Seller.P191.trial.change Seller.P191.checked 0 3 rfl
def Seller.P191.intervention : Trial.Variant := ⟨0,[[7000,70,7070]]⟩
theorem Seller.P191.intervention_rejected : Seller.P191.trial.Disagrees Seller.P191.intervention :=
  Seller.P191.trial.reject Seller.P191.checked Seller.P191.intervention rfl
def Seller.P191.ruleChange : Trial.Variant := ⟨0,[[7000,70,7070]]⟩
theorem Seller.P191.ruleChange_rejected : Seller.P191.trial.Disagrees Seller.P191.ruleChange :=
  Seller.P191.trial.reject Seller.P191.checked Seller.P191.ruleChange rfl

theorem Seller.P192.sensitive : Seller.P192.trial.Sensitive :=
  Seller.P192.trial.change Seller.P192.checked 0 1 rfl
def Seller.P192.intervention : Trial.Variant := ⟨6,[[300,1,1,1]]⟩
theorem Seller.P192.intervention_rejected : Seller.P192.trial.Disagrees Seller.P192.intervention :=
  Seller.P192.trial.reject Seller.P192.checked Seller.P192.intervention rfl
def Seller.P192.ruleChange : Trial.Variant := ⟨6,[[300,1,1,1]]⟩
theorem Seller.P192.ruleChange_rejected : Seller.P192.trial.Disagrees Seller.P192.ruleChange :=
  Seller.P192.trial.reject Seller.P192.checked Seller.P192.ruleChange rfl

theorem Takeover.P193.sensitive : Takeover.P193.trial.Sensitive :=
  Takeover.P193.trial.change Takeover.P193.checked 0 5 rfl
def Takeover.P193.intervention : Trial.Variant := ⟨1,[[1,1,1,0,0]]⟩
theorem Takeover.P193.intervention_rejected : Takeover.P193.trial.Disagrees Takeover.P193.intervention :=
  Takeover.P193.trial.reject Takeover.P193.checked Takeover.P193.intervention rfl
def Takeover.P193.ruleChange : Trial.Variant := ⟨0,[[4,4,0,1,4]]⟩
theorem Takeover.P193.ruleChange_rejected : Takeover.P193.trial.Disagrees Takeover.P193.ruleChange :=
  Takeover.P193.trial.reject Takeover.P193.checked Takeover.P193.ruleChange rfl

theorem Takeover.P194.sensitive : Takeover.P194.trial.Sensitive :=
  Takeover.P194.trial.change Takeover.P194.checked 0 4 rfl
def Takeover.P194.intervention : Trial.Variant := ⟨4,[[4,7,6]]⟩
theorem Takeover.P194.intervention_rejected : Takeover.P194.trial.Disagrees Takeover.P194.intervention :=
  Takeover.P194.trial.reject Takeover.P194.checked Takeover.P194.intervention rfl
def Takeover.P194.ruleChange : Trial.Variant := ⟨4,[[4,7,6]]⟩
theorem Takeover.P194.ruleChange_rejected : Takeover.P194.trial.Disagrees Takeover.P194.ruleChange :=
  Takeover.P194.trial.reject Takeover.P194.checked Takeover.P194.ruleChange rfl

theorem Takeover.P195.sensitive : Takeover.P195.trial.Sensitive :=
  Takeover.P195.trial.change Takeover.P195.checked 0 1 rfl
def Takeover.P195.intervention : Trial.Variant := ⟨0,[[0,1,2,0]]⟩
theorem Takeover.P195.intervention_rejected : Takeover.P195.trial.Disagrees Takeover.P195.intervention :=
  Takeover.P195.trial.reject Takeover.P195.checked Takeover.P195.intervention rfl
def Takeover.P195.ruleChange : Trial.Variant := ⟨1,[[1,1,1,0]]⟩
theorem Takeover.P195.ruleChange_rejected : Takeover.P195.trial.Disagrees Takeover.P195.ruleChange :=
  Takeover.P195.trial.reject Takeover.P195.checked Takeover.P195.ruleChange rfl

theorem Takeover.P196.sensitive : Takeover.P196.trial.Sensitive :=
  Takeover.P196.trial.change Takeover.P196.checked 0 1 rfl
def Takeover.P196.intervention : Trial.Variant := ⟨1,[[0,0]]⟩
theorem Takeover.P196.intervention_rejected : Takeover.P196.trial.Disagrees Takeover.P196.intervention :=
  Takeover.P196.trial.reject Takeover.P196.checked Takeover.P196.intervention rfl
def Takeover.P196.ruleChange : Trial.Variant := ⟨4,[[0,0]]⟩
theorem Takeover.P196.ruleChange_rejected : Takeover.P196.trial.Disagrees Takeover.P196.ruleChange :=
  Takeover.P196.trial.reject Takeover.P196.checked Takeover.P196.ruleChange rfl

theorem Takeover.P197.sensitive : Takeover.P197.trial.Sensitive :=
  Takeover.P197.trial.change Takeover.P197.checked 0 4 rfl
def Takeover.P197.intervention : Trial.Variant := ⟨2,[[1,100,80]]⟩
theorem Takeover.P197.intervention_rejected : Takeover.P197.trial.Disagrees Takeover.P197.intervention :=
  Takeover.P197.trial.reject Takeover.P197.checked Takeover.P197.intervention rfl
def Takeover.P197.ruleChange : Trial.Variant := ⟨1,[[1,100,80]]⟩
theorem Takeover.P197.ruleChange_rejected : Takeover.P197.trial.Disagrees Takeover.P197.ruleChange :=
  Takeover.P197.trial.reject Takeover.P197.checked Takeover.P197.ruleChange rfl

theorem PledgeMove.P198.sensitive : PledgeMove.P198.trial.Sensitive :=
  PledgeMove.P198.trial.change PledgeMove.P198.checked 0 1 rfl
def PledgeMove.P198.intervention : Trial.Variant := ⟨0,[[0,0,0,0]]⟩
theorem PledgeMove.P198.intervention_rejected : PledgeMove.P198.trial.Disagrees PledgeMove.P198.intervention :=
  PledgeMove.P198.trial.reject PledgeMove.P198.checked PledgeMove.P198.intervention rfl
def PledgeMove.P198.ruleChange : Trial.Variant := ⟨4,[[1,7,5,81]]⟩
theorem PledgeMove.P198.ruleChange_rejected : PledgeMove.P198.trial.Disagrees PledgeMove.P198.ruleChange :=
  PledgeMove.P198.trial.reject PledgeMove.P198.checked PledgeMove.P198.ruleChange rfl

theorem PledgeMove.P199.sensitive : PledgeMove.P199.trial.Sensitive :=
  PledgeMove.P199.trial.change PledgeMove.P199.checked 0 1 rfl
def PledgeMove.P199.intervention : Trial.Variant := ⟨1,[[0,1,70,60]]⟩
theorem PledgeMove.P199.intervention_rejected : PledgeMove.P199.trial.Disagrees PledgeMove.P199.intervention :=
  PledgeMove.P199.trial.reject PledgeMove.P199.checked PledgeMove.P199.intervention rfl
def PledgeMove.P199.ruleChange : Trial.Variant := ⟨0,[[0,0,0,0]]⟩
theorem PledgeMove.P199.ruleChange_rejected : PledgeMove.P199.trial.Disagrees PledgeMove.P199.ruleChange :=
  PledgeMove.P199.trial.reject PledgeMove.P199.checked PledgeMove.P199.ruleChange rfl

theorem PledgeMove.P200.sensitive : PledgeMove.P200.trial.Sensitive :=
  PledgeMove.P200.trial.change PledgeMove.P200.checked 0 1 rfl
def PledgeMove.P200.intervention : Trial.Variant := ⟨1,[[1,7,70]]⟩
theorem PledgeMove.P200.intervention_rejected : PledgeMove.P200.trial.Disagrees PledgeMove.P200.intervention :=
  PledgeMove.P200.trial.reject PledgeMove.P200.checked PledgeMove.P200.intervention rfl
def PledgeMove.P200.ruleChange : Trial.Variant := ⟨1,[[1,7,70]]⟩
theorem PledgeMove.P200.ruleChange_rejected : PledgeMove.P200.trial.Disagrees PledgeMove.P200.ruleChange :=
  PledgeMove.P200.trial.reject PledgeMove.P200.checked PledgeMove.P200.ruleChange rfl

theorem Succession.P201.sensitive : Succession.P201.trial.Sensitive :=
  Succession.P201.trial.change Succession.P201.checked 0 2 rfl
def Succession.P201.intervention : Trial.Variant := ⟨0,[[90,50,40,0]]⟩
theorem Succession.P201.intervention_rejected : Succession.P201.trial.Disagrees Succession.P201.intervention :=
  Succession.P201.trial.reject Succession.P201.checked Succession.P201.intervention rfl
def Succession.P201.ruleChange : Trial.Variant := ⟨0,[[90,70,70,0]]⟩
theorem Succession.P201.ruleChange_rejected : Succession.P201.trial.Disagrees Succession.P201.ruleChange :=
  Succession.P201.trial.reject Succession.P201.checked Succession.P201.ruleChange rfl

theorem Succession.P202.sensitive : Succession.P202.trial.Sensitive :=
  Succession.P202.trial.change Succession.P202.checked 0 1 rfl
def Succession.P202.intervention : Trial.Variant := ⟨0,[[6,0,1,100]]⟩
theorem Succession.P202.intervention_rejected : Succession.P202.trial.Disagrees Succession.P202.intervention :=
  Succession.P202.trial.reject Succession.P202.checked Succession.P202.intervention rfl
def Succession.P202.ruleChange : Trial.Variant := ⟨1,[[7,4,0,100]]⟩
theorem Succession.P202.ruleChange_rejected : Succession.P202.trial.Disagrees Succession.P202.ruleChange :=
  Succession.P202.trial.reject Succession.P202.checked Succession.P202.ruleChange rfl

theorem Succession.P203.sensitive : Succession.P203.trial.Sensitive :=
  Succession.P203.trial.change Succession.P203.checked 0 1 rfl
def Succession.P203.intervention : Trial.Variant := ⟨0,[[0,0,1,1,0,0,0]]⟩
theorem Succession.P203.intervention_rejected : Succession.P203.trial.Disagrees Succession.P203.intervention :=
  Succession.P203.trial.reject Succession.P203.checked Succession.P203.intervention rfl
def Succession.P203.ruleChange : Trial.Variant := ⟨0,[[1,0,1,1,0,0,0]]⟩
theorem Succession.P203.ruleChange_rejected : Succession.P203.trial.Disagrees Succession.P203.ruleChange :=
  Succession.P203.trial.reject Succession.P203.checked Succession.P203.ruleChange rfl

theorem WorkLoss.P204.sensitive : WorkLoss.P204.trial.Sensitive :=
  WorkLoss.P204.trial.change WorkLoss.P204.checked 0 1 rfl
def WorkLoss.P204.intervention : Trial.Variant := ⟨1,[[0,40,1,0]]⟩
theorem WorkLoss.P204.intervention_rejected : WorkLoss.P204.trial.Disagrees WorkLoss.P204.intervention :=
  WorkLoss.P204.trial.reject WorkLoss.P204.checked WorkLoss.P204.intervention rfl
def WorkLoss.P204.ruleChange : Trial.Variant := ⟨1,[[0,40,1,0]]⟩
theorem WorkLoss.P204.ruleChange_rejected : WorkLoss.P204.trial.Disagrees WorkLoss.P204.ruleChange :=
  WorkLoss.P204.trial.reject WorkLoss.P204.checked WorkLoss.P204.ruleChange rfl

theorem WorkLoss.P205.sensitive : WorkLoss.P205.trial.Sensitive :=
  WorkLoss.P205.trial.change WorkLoss.P205.checked 0 1 rfl
def WorkLoss.P205.intervention : Trial.Variant := ⟨0,[[60,30,20,55,1]]⟩
theorem WorkLoss.P205.intervention_rejected : WorkLoss.P205.trial.Disagrees WorkLoss.P205.intervention :=
  WorkLoss.P205.trial.reject WorkLoss.P205.checked WorkLoss.P205.intervention rfl
def WorkLoss.P205.ruleChange : Trial.Variant := ⟨0,[[60,40,20,85,1]]⟩
theorem WorkLoss.P205.ruleChange_rejected : WorkLoss.P205.trial.Disagrees WorkLoss.P205.ruleChange :=
  WorkLoss.P205.trial.reject WorkLoss.P205.checked WorkLoss.P205.ruleChange rfl

theorem WorkLoss.P206.sensitive : WorkLoss.P206.trial.Sensitive :=
  WorkLoss.P206.trial.change WorkLoss.P206.checked 1 2 rfl
def WorkLoss.P206.intervention : Trial.Variant := ⟨0,[[1,1,6,20]]⟩
theorem WorkLoss.P206.intervention_rejected : WorkLoss.P206.trial.Disagrees WorkLoss.P206.intervention :=
  WorkLoss.P206.trial.reject WorkLoss.P206.checked WorkLoss.P206.intervention rfl
def WorkLoss.P206.ruleChange : Trial.Variant := ⟨0,[[1,1,8,24]]⟩
theorem WorkLoss.P206.ruleChange_rejected : WorkLoss.P206.trial.Disagrees WorkLoss.P206.ruleChange :=
  WorkLoss.P206.trial.reject WorkLoss.P206.checked WorkLoss.P206.ruleChange rfl

theorem Opportunity.P207.sensitive : Opportunity.P207.trial.Sensitive :=
  Opportunity.P207.trial.change Opportunity.P207.checked 0 1 rfl
def Opportunity.P207.intervention : Trial.Variant := ⟨0,[[100,100,1]]⟩
theorem Opportunity.P207.intervention_rejected : Opportunity.P207.trial.Disagrees Opportunity.P207.intervention :=
  Opportunity.P207.trial.reject Opportunity.P207.checked Opportunity.P207.intervention rfl
def Opportunity.P207.ruleChange : Trial.Variant := ⟨0,[[100,100,1]]⟩
theorem Opportunity.P207.ruleChange_rejected : Opportunity.P207.trial.Disagrees Opportunity.P207.ruleChange :=
  Opportunity.P207.trial.reject Opportunity.P207.checked Opportunity.P207.ruleChange rfl

theorem Opportunity.P208.sensitive : Opportunity.P208.trial.Sensitive :=
  Opportunity.P208.trial.change Opportunity.P208.checked 0 2 rfl
def Opportunity.P208.intervention : Trial.Variant := ⟨0,[[4,0,0]]⟩
theorem Opportunity.P208.intervention_rejected : Opportunity.P208.trial.Disagrees Opportunity.P208.intervention :=
  Opportunity.P208.trial.reject Opportunity.P208.checked Opportunity.P208.intervention rfl
def Opportunity.P208.ruleChange : Trial.Variant := ⟨1,[[2,0,0]]⟩
theorem Opportunity.P208.ruleChange_rejected : Opportunity.P208.trial.Disagrees Opportunity.P208.ruleChange :=
  Opportunity.P208.trial.reject Opportunity.P208.checked Opportunity.P208.ruleChange rfl

theorem Opportunity.P209.sensitive : Opportunity.P209.trial.Sensitive :=
  Opportunity.P209.trial.change Opportunity.P209.checked 0 4 rfl
def Opportunity.P209.intervention : Trial.Variant := ⟨2,[[1,0,3,4]]⟩
theorem Opportunity.P209.intervention_rejected : Opportunity.P209.trial.Disagrees Opportunity.P209.intervention :=
  Opportunity.P209.trial.reject Opportunity.P209.checked Opportunity.P209.intervention rfl
def Opportunity.P209.ruleChange : Trial.Variant := ⟨4,[[1,0,3,4]]⟩
theorem Opportunity.P209.ruleChange_rejected : Opportunity.P209.trial.Disagrees Opportunity.P209.ruleChange :=
  Opportunity.P209.trial.reject Opportunity.P209.checked Opportunity.P209.ruleChange rfl

theorem Replace.P210.sensitive : Replace.P210.trial.Sensitive :=
  Replace.P210.trial.change Replace.P210.checked 0 5 rfl
def Replace.P210.intervention : Trial.Variant := ⟨0,[[0,600,1]]⟩
theorem Replace.P210.intervention_rejected : Replace.P210.trial.Disagrees Replace.P210.intervention :=
  Replace.P210.trial.reject Replace.P210.checked Replace.P210.intervention rfl
def Replace.P210.ruleChange : Trial.Variant := ⟨0,[[0,0,0]]⟩
theorem Replace.P210.ruleChange_rejected : Replace.P210.trial.Disagrees Replace.P210.ruleChange :=
  Replace.P210.trial.reject Replace.P210.checked Replace.P210.ruleChange rfl

theorem Replace.P211.sensitive : Replace.P211.trial.Sensitive :=
  Replace.P211.trial.change Replace.P211.checked 0 1 rfl
def Replace.P211.intervention : Trial.Variant := ⟨1,[[20,11,1,90]]⟩
theorem Replace.P211.intervention_rejected : Replace.P211.trial.Disagrees Replace.P211.intervention :=
  Replace.P211.trial.reject Replace.P211.checked Replace.P211.intervention rfl
def Replace.P211.ruleChange : Trial.Variant := ⟨0,[[30,0,1,100]]⟩
theorem Replace.P211.ruleChange_rejected : Replace.P211.trial.Disagrees Replace.P211.ruleChange :=
  Replace.P211.trial.reject Replace.P211.checked Replace.P211.ruleChange rfl

theorem Replace.P212.sensitive : Replace.P212.trial.Sensitive :=
  Replace.P212.trial.change Replace.P212.checked 0 1 rfl
def Replace.P212.intervention : Trial.Variant := ⟨1,[[0,1200,1]]⟩
theorem Replace.P212.intervention_rejected : Replace.P212.trial.Disagrees Replace.P212.intervention :=
  Replace.P212.trial.reject Replace.P212.checked Replace.P212.intervention rfl
def Replace.P212.ruleChange : Trial.Variant := ⟨4,[[0,600,1]]⟩
theorem Replace.P212.ruleChange_rejected : Replace.P212.trial.Disagrees Replace.P212.ruleChange :=
  Replace.P212.trial.reject Replace.P212.checked Replace.P212.ruleChange rfl

theorem Recover.P213.sensitive : Recover.P213.trial.Sensitive :=
  Recover.P213.trial.change Recover.P213.checked 0 1 rfl
def Recover.P213.intervention : Trial.Variant := ⟨0,[[49,0,50,0,1]]⟩
theorem Recover.P213.intervention_rejected : Recover.P213.trial.Disagrees Recover.P213.intervention :=
  Recover.P213.trial.reject Recover.P213.checked Recover.P213.intervention rfl
def Recover.P213.ruleChange : Trial.Variant := ⟨0,[[50,0,50,1,1]]⟩
theorem Recover.P213.ruleChange_rejected : Recover.P213.trial.Disagrees Recover.P213.ruleChange :=
  Recover.P213.trial.reject Recover.P213.checked Recover.P213.ruleChange rfl

theorem Recover.P214.sensitive : Recover.P214.trial.Sensitive :=
  Recover.P214.trial.change Recover.P214.checked 0 1 rfl
def Recover.P214.intervention : Trial.Variant := ⟨2,[[40,90,130]]⟩
theorem Recover.P214.intervention_rejected : Recover.P214.trial.Disagrees Recover.P214.intervention :=
  Recover.P214.trial.reject Recover.P214.checked Recover.P214.intervention rfl
def Recover.P214.ruleChange : Trial.Variant := ⟨0,[[40,60,100]]⟩
theorem Recover.P214.ruleChange_rejected : Recover.P214.trial.Disagrees Recover.P214.ruleChange :=
  Recover.P214.trial.reject Recover.P214.checked Recover.P214.ruleChange rfl

theorem Interest.P215.sensitive : Interest.P215.trial.Sensitive :=
  Interest.P215.trial.change Interest.P215.checked 0 1 rfl
def Interest.P215.intervention : Trial.Variant := ⟨0,[[150,120,70,5000]]⟩
theorem Interest.P215.intervention_rejected : Interest.P215.trial.Disagrees Interest.P215.intervention :=
  Interest.P215.trial.reject Interest.P215.checked Interest.P215.intervention rfl
def Interest.P215.ruleChange : Trial.Variant := ⟨0,[[100,80,110,5000]]⟩
theorem Interest.P215.ruleChange_rejected : Interest.P215.trial.Disagrees Interest.P215.ruleChange :=
  Interest.P215.trial.reject Interest.P215.checked Interest.P215.ruleChange rfl

theorem Interest.P216.sensitive : Interest.P216.trial.Sensitive :=
  Interest.P216.trial.change Interest.P216.checked 0 1 rfl
def Interest.P216.intervention : Trial.Variant := ⟨0,[[150,151,151]]⟩
theorem Interest.P216.intervention_rejected : Interest.P216.trial.Disagrees Interest.P216.intervention :=
  Interest.P216.trial.reject Interest.P216.checked Interest.P216.intervention rfl
def Interest.P216.ruleChange : Trial.Variant := ⟨0,[[150,151,151]]⟩
theorem Interest.P216.ruleChange_rejected : Interest.P216.trial.Disagrees Interest.P216.ruleChange :=
  Interest.P216.trial.reject Interest.P216.checked Interest.P216.ruleChange rfl

theorem Interest.P217.sensitive : Interest.P217.trial.Sensitive :=
  Interest.P217.trial.change Interest.P217.checked 0 1 rfl
def Interest.P217.intervention : Trial.Variant := ⟨0,[[1,3,0,50]]⟩
theorem Interest.P217.intervention_rejected : Interest.P217.trial.Disagrees Interest.P217.intervention :=
  Interest.P217.trial.reject Interest.P217.checked Interest.P217.intervention rfl
def Interest.P217.ruleChange : Trial.Variant := ⟨0,[[1,3,0,50]]⟩
theorem Interest.P217.ruleChange_rejected : Interest.P217.trial.Disagrees Interest.P217.ruleChange :=
  Interest.P217.trial.reject Interest.P217.checked Interest.P217.ruleChange rfl

theorem Charge.P218.sensitive : Charge.P218.trial.Sensitive :=
  Charge.P218.trial.change Charge.P218.checked 0 1 rfl
def Charge.P218.intervention : Trial.Variant := ⟨0,[[0,40,40,40]]⟩
theorem Charge.P218.intervention_rejected : Charge.P218.trial.Disagrees Charge.P218.intervention :=
  Charge.P218.trial.reject Charge.P218.checked Charge.P218.intervention rfl
def Charge.P218.ruleChange : Trial.Variant := ⟨0,[[0,40,0,100]]⟩
theorem Charge.P218.ruleChange_rejected : Charge.P218.trial.Disagrees Charge.P218.ruleChange :=
  Charge.P218.trial.reject Charge.P218.checked Charge.P218.ruleChange rfl

theorem Charge.P219.sensitive : Charge.P219.trial.Sensitive :=
  Charge.P219.trial.change Charge.P219.checked 0 1 rfl
def Charge.P219.intervention : Trial.Variant := ⟨1,[[1,201,201]]⟩
theorem Charge.P219.intervention_rejected : Charge.P219.trial.Disagrees Charge.P219.intervention :=
  Charge.P219.trial.reject Charge.P219.checked Charge.P219.intervention rfl
def Charge.P219.ruleChange : Trial.Variant := ⟨1,[[1,201,201]]⟩
theorem Charge.P219.ruleChange_rejected : Charge.P219.trial.Disagrees Charge.P219.ruleChange :=
  Charge.P219.trial.reject Charge.P219.checked Charge.P219.ruleChange rfl

theorem Charge.P220.sensitive : Charge.P220.trial.Sensitive :=
  Charge.P220.trial.change Charge.P220.checked 0 1 rfl
def Charge.P220.intervention : Trial.Variant := ⟨1,[[200,400,1,200]]⟩
theorem Charge.P220.intervention_rejected : Charge.P220.trial.Disagrees Charge.P220.intervention :=
  Charge.P220.trial.reject Charge.P220.checked Charge.P220.intervention rfl
def Charge.P220.ruleChange : Trial.Variant := ⟨0,[[200,400,2,0]]⟩
theorem Charge.P220.ruleChange_rejected : Charge.P220.trial.Disagrees Charge.P220.ruleChange :=
  Charge.P220.trial.reject Charge.P220.checked Charge.P220.ruleChange rfl

theorem Machine.P221.sensitive : Machine.P221.trial.Sensitive :=
  Machine.P221.trial.change Machine.P221.checked 0 1 rfl
def Machine.P221.intervention : Trial.Variant := ⟨0,[[0,0,0,1]]⟩
theorem Machine.P221.intervention_rejected : Machine.P221.trial.Disagrees Machine.P221.intervention :=
  Machine.P221.trial.reject Machine.P221.checked Machine.P221.intervention rfl
def Machine.P221.ruleChange : Trial.Variant := ⟨0,[[0,0,0,1]]⟩
theorem Machine.P221.ruleChange_rejected : Machine.P221.trial.Disagrees Machine.P221.ruleChange :=
  Machine.P221.trial.reject Machine.P221.checked Machine.P221.ruleChange rfl

theorem Machine.P222.sensitive : Machine.P222.trial.Sensitive :=
  Machine.P222.trial.change Machine.P222.checked 0 1 rfl
def Machine.P222.intervention : Trial.Variant := ⟨5,[[0,0,0,1]]⟩
theorem Machine.P222.intervention_rejected : Machine.P222.trial.Disagrees Machine.P222.intervention :=
  Machine.P222.trial.reject Machine.P222.checked Machine.P222.intervention rfl
def Machine.P222.ruleChange : Trial.Variant := ⟨5,[[0,0,0,1]]⟩
theorem Machine.P222.ruleChange_rejected : Machine.P222.trial.Disagrees Machine.P222.ruleChange :=
  Machine.P222.trial.reject Machine.P222.checked Machine.P222.ruleChange rfl

theorem Machine.P223.sensitive : Machine.P223.trial.Sensitive :=
  Machine.P223.trial.change Machine.P223.checked 0 2 rfl
def Machine.P223.intervention : Trial.Variant := ⟨0,[[0,1,1]]⟩
theorem Machine.P223.intervention_rejected : Machine.P223.trial.Disagrees Machine.P223.intervention :=
  Machine.P223.trial.reject Machine.P223.checked Machine.P223.intervention rfl
def Machine.P223.ruleChange : Trial.Variant := ⟨2,[[0,1,0]]⟩
theorem Machine.P223.ruleChange_rejected : Machine.P223.trial.Disagrees Machine.P223.ruleChange :=
  Machine.P223.trial.reject Machine.P223.checked Machine.P223.ruleChange rfl

theorem Remission.P224.sensitive : Remission.P224.trial.Sensitive :=
  Remission.P224.trial.change Remission.P224.checked 0 1 rfl
def Remission.P224.intervention : Trial.Variant := ⟨0,[[30,50,20,30]]⟩
theorem Remission.P224.intervention_rejected : Remission.P224.trial.Disagrees Remission.P224.intervention :=
  Remission.P224.trial.reject Remission.P224.checked Remission.P224.intervention rfl
def Remission.P224.ruleChange : Trial.Variant := ⟨8,[[29,50,21,30]]⟩
theorem Remission.P224.ruleChange_rejected : Remission.P224.trial.Disagrees Remission.P224.ruleChange :=
  Remission.P224.trial.reject Remission.P224.checked Remission.P224.ruleChange rfl

theorem Remission.P225.sensitive : Remission.P225.trial.Sensitive :=
  Remission.P225.trial.change Remission.P225.checked 0 1 rfl
def Remission.P225.intervention : Trial.Variant := ⟨1,[[1,0,6,0]]⟩
theorem Remission.P225.intervention_rejected : Remission.P225.trial.Disagrees Remission.P225.intervention :=
  Remission.P225.trial.reject Remission.P225.checked Remission.P225.intervention rfl
def Remission.P225.ruleChange : Trial.Variant := ⟨1,[[1,0,6,0]]⟩
theorem Remission.P225.ruleChange_rejected : Remission.P225.trial.Disagrees Remission.P225.ruleChange :=
  Remission.P225.trial.reject Remission.P225.checked Remission.P225.ruleChange rfl

theorem Additional.P226.sensitive : Additional.P226.trial.Sensitive :=
  Additional.P226.trial.change Additional.P226.checked 0 3 rfl
def Additional.P226.intervention : Trial.Variant := ⟨0,[[100,80,0,80,1]]⟩
theorem Additional.P226.intervention_rejected : Additional.P226.trial.Disagrees Additional.P226.intervention :=
  Additional.P226.trial.reject Additional.P226.checked Additional.P226.intervention rfl
def Additional.P226.ruleChange : Trial.Variant := ⟨0,[[100,80,30,80,1]]⟩
theorem Additional.P226.ruleChange_rejected : Additional.P226.trial.Disagrees Additional.P226.ruleChange :=
  Additional.P226.trial.reject Additional.P226.checked Additional.P226.ruleChange rfl

theorem Additional.P227.sensitive : Additional.P227.trial.Sensitive :=
  Additional.P227.trial.change Additional.P227.checked 0 1 rfl
def Additional.P227.intervention : Trial.Variant := ⟨0,[[220000,250000,220000,80000]]⟩
theorem Additional.P227.intervention_rejected : Additional.P227.trial.Disagrees Additional.P227.intervention :=
  Additional.P227.trial.reject Additional.P227.checked Additional.P227.intervention rfl
def Additional.P227.ruleChange : Trial.Variant := ⟨0,[[220000,220000,250000,50000]]⟩
theorem Additional.P227.ruleChange_rejected : Additional.P227.trial.Disagrees Additional.P227.ruleChange :=
  Additional.P227.trial.reject Additional.P227.checked Additional.P227.ruleChange rfl

theorem Additional.P228.sensitive : Additional.P228.trial.Sensitive :=
  Additional.P228.trial.change Additional.P228.checked 0 1 rfl
def Additional.P228.intervention : Trial.Variant := ⟨5,[[100,0,0,100]]⟩
theorem Additional.P228.intervention_rejected : Additional.P228.trial.Disagrees Additional.P228.intervention :=
  Additional.P228.trial.reject Additional.P228.checked Additional.P228.intervention rfl
def Additional.P228.ruleChange : Trial.Variant := ⟨5,[[100,0,0,100]]⟩
theorem Additional.P228.ruleChange_rejected : Additional.P228.trial.Disagrees Additional.P228.ruleChange :=
  Additional.P228.trial.reject Additional.P228.checked Additional.P228.ruleChange rfl

theorem Additional.P229.sensitive : Additional.P229.trial.Sensitive :=
  Additional.P229.trial.change Additional.P229.checked 0 1 rfl
def Additional.P229.intervention : Trial.Variant := ⟨0,[[100,0,0,0,0]]⟩
theorem Additional.P229.intervention_rejected : Additional.P229.trial.Disagrees Additional.P229.intervention :=
  Additional.P229.trial.reject Additional.P229.checked Additional.P229.intervention rfl
def Additional.P229.ruleChange : Trial.Variant := ⟨4,[[100,100,0,130,1]]⟩
theorem Additional.P229.ruleChange_rejected : Additional.P229.trial.Disagrees Additional.P229.ruleChange :=
  Additional.P229.trial.reject Additional.P229.checked Additional.P229.ruleChange rfl

theorem Ceilings.P230.sensitive : Ceilings.P230.trial.Sensitive :=
  Ceilings.P230.trial.change Ceilings.P230.checked 0 1 rfl
def Ceilings.P230.intervention : Trial.Variant := ⟨1,[[1,100,80,1]]⟩
theorem Ceilings.P230.intervention_rejected : Ceilings.P230.trial.Disagrees Ceilings.P230.intervention :=
  Ceilings.P230.trial.reject Ceilings.P230.checked Ceilings.P230.intervention rfl
def Ceilings.P230.ruleChange : Trial.Variant := ⟨1,[[2,100,100,1]]⟩
theorem Ceilings.P230.ruleChange_rejected : Ceilings.P230.trial.Disagrees Ceilings.P230.ruleChange :=
  Ceilings.P230.trial.reject Ceilings.P230.checked Ceilings.P230.ruleChange rfl

theorem Ceilings.P231.sensitive : Ceilings.P231.trial.Sensitive :=
  Ceilings.P231.trial.change Ceilings.P231.checked 0 1 rfl
def Ceilings.P231.intervention : Trial.Variant := ⟨0,[[1,100,30,1]]⟩
theorem Ceilings.P231.intervention_rejected : Ceilings.P231.trial.Disagrees Ceilings.P231.intervention :=
  Ceilings.P231.trial.reject Ceilings.P231.checked Ceilings.P231.intervention rfl
def Ceilings.P231.ruleChange : Trial.Variant := ⟨0,[[1,100,30,1]]⟩
theorem Ceilings.P231.ruleChange_rejected : Ceilings.P231.trial.Disagrees Ceilings.P231.ruleChange :=
  Ceilings.P231.trial.reject Ceilings.P231.checked Ceilings.P231.ruleChange rfl

theorem Fault.P232.sensitive : Fault.P232.trial.Sensitive :=
  Fault.P232.trial.change Fault.P232.checked 0 1 rfl
def Fault.P232.intervention : Trial.Variant := ⟨1,[[1,0,0]]⟩
theorem Fault.P232.intervention_rejected : Fault.P232.trial.Disagrees Fault.P232.intervention :=
  Fault.P232.trial.reject Fault.P232.checked Fault.P232.intervention rfl
def Fault.P232.ruleChange : Trial.Variant := ⟨3,[[1,0,0]]⟩
theorem Fault.P232.ruleChange_rejected : Fault.P232.trial.Disagrees Fault.P232.ruleChange :=
  Fault.P232.trial.reject Fault.P232.checked Fault.P232.ruleChange rfl

theorem Fault.P233.sensitive : Fault.P233.trial.Sensitive :=
  Fault.P233.trial.change Fault.P233.checked 0 2 rfl
def Fault.P233.intervention : Trial.Variant := ⟨0,[[3,0,2]]⟩
theorem Fault.P233.intervention_rejected : Fault.P233.trial.Disagrees Fault.P233.intervention :=
  Fault.P233.trial.reject Fault.P233.checked Fault.P233.intervention rfl
def Fault.P233.ruleChange : Trial.Variant := ⟨0,[[3,0,2]]⟩
theorem Fault.P233.ruleChange_rejected : Fault.P233.trial.Disagrees Fault.P233.ruleChange :=
  Fault.P233.trial.reject Fault.P233.checked Fault.P233.ruleChange rfl

theorem Fault.P234.sensitive : Fault.P234.trial.Sensitive :=
  Fault.P234.trial.change Fault.P234.checked 0 1 rfl
def Fault.P234.intervention : Trial.Variant := ⟨0,[[1,0,0]]⟩
theorem Fault.P234.intervention_rejected : Fault.P234.trial.Disagrees Fault.P234.intervention :=
  Fault.P234.trial.reject Fault.P234.checked Fault.P234.intervention rfl
def Fault.P234.ruleChange : Trial.Variant := ⟨0,[[6,0,0]]⟩
theorem Fault.P234.ruleChange_rejected : Fault.P234.trial.Disagrees Fault.P234.ruleChange :=
  Fault.P234.trial.reject Fault.P234.checked Fault.P234.ruleChange rfl

theorem Fault.P235.sensitive : Fault.P235.trial.Sensitive :=
  Fault.P235.trial.change Fault.P235.checked 0 1 rfl
def Fault.P235.intervention : Trial.Variant := ⟨0,[[2,30,0]]⟩
theorem Fault.P235.intervention_rejected : Fault.P235.trial.Disagrees Fault.P235.intervention :=
  Fault.P235.trial.reject Fault.P235.checked Fault.P235.intervention rfl
def Fault.P235.ruleChange : Trial.Variant := ⟨4,[[1,90,0]]⟩
theorem Fault.P235.ruleChange_rejected : Fault.P235.trial.Disagrees Fault.P235.ruleChange :=
  Fault.P235.trial.reject Fault.P235.checked Fault.P235.ruleChange rfl

theorem Actors.P236.sensitive : Actors.P236.trial.Sensitive :=
  Actors.P236.trial.change Actors.P236.checked 0 1 rfl
def Actors.P236.intervention : Trial.Variant := ⟨3,[[10,40,0]]⟩
theorem Actors.P236.intervention_rejected : Actors.P236.trial.Disagrees Actors.P236.intervention :=
  Actors.P236.trial.reject Actors.P236.checked Actors.P236.intervention rfl
def Actors.P236.ruleChange : Trial.Variant := ⟨3,[[10,40,0]]⟩
theorem Actors.P236.ruleChange_rejected : Actors.P236.trial.Disagrees Actors.P236.ruleChange :=
  Actors.P236.trial.reject Actors.P236.checked Actors.P236.ruleChange rfl

theorem Actors.P237.sensitive : Actors.P237.trial.Sensitive :=
  Actors.P237.trial.change Actors.P237.checked 0 3 rfl
def Actors.P237.intervention : Trial.Variant := ⟨0,[[10,40,0]]⟩
theorem Actors.P237.intervention_rejected : Actors.P237.trial.Disagrees Actors.P237.intervention :=
  Actors.P237.trial.reject Actors.P237.checked Actors.P237.intervention rfl
def Actors.P237.ruleChange : Trial.Variant := ⟨0,[[10,40,0]]⟩
theorem Actors.P237.ruleChange_rejected : Actors.P237.trial.Disagrees Actors.P237.ruleChange :=
  Actors.P237.trial.reject Actors.P237.checked Actors.P237.ruleChange rfl

theorem SharedFault.P238.sensitive : SharedFault.P238.trial.Sensitive :=
  SharedFault.P238.trial.change SharedFault.P238.checked 0 4 rfl
def SharedFault.P238.intervention : Trial.Variant := ⟨0,[[1,2,0,0]]⟩
theorem SharedFault.P238.intervention_rejected : SharedFault.P238.trial.Disagrees SharedFault.P238.intervention :=
  SharedFault.P238.trial.reject SharedFault.P238.checked SharedFault.P238.intervention rfl
def SharedFault.P238.ruleChange : Trial.Variant := ⟨0,[[1,2,0,0]]⟩
theorem SharedFault.P238.ruleChange_rejected : SharedFault.P238.trial.Disagrees SharedFault.P238.ruleChange :=
  SharedFault.P238.trial.reject SharedFault.P238.checked SharedFault.P238.ruleChange rfl

theorem SharedFault.P239.sensitive : SharedFault.P239.trial.Sensitive :=
  SharedFault.P239.trial.change SharedFault.P239.checked 0 1 rfl
def SharedFault.P239.intervention : Trial.Variant := ⟨0,[[0,0,0,0]]⟩
theorem SharedFault.P239.intervention_rejected : SharedFault.P239.trial.Disagrees SharedFault.P239.intervention :=
  SharedFault.P239.trial.reject SharedFault.P239.checked SharedFault.P239.intervention rfl
def SharedFault.P239.ruleChange : Trial.Variant := ⟨5,[[0,0,90,1]]⟩
theorem SharedFault.P239.ruleChange_rejected : SharedFault.P239.trial.Disagrees SharedFault.P239.ruleChange :=
  SharedFault.P239.trial.reject SharedFault.P239.checked SharedFault.P239.ruleChange rfl

theorem Hindrance.P240.sensitive : Hindrance.P240.trial.Sensitive :=
  Hindrance.P240.trial.change Hindrance.P240.checked 0 1 rfl
def Hindrance.P240.intervention : Trial.Variant := ⟨4,[[1,1,40]]⟩
theorem Hindrance.P240.intervention_rejected : Hindrance.P240.trial.Disagrees Hindrance.P240.intervention :=
  Hindrance.P240.trial.reject Hindrance.P240.checked Hindrance.P240.intervention rfl
def Hindrance.P240.ruleChange : Trial.Variant := ⟨2,[[1,1,40]]⟩
theorem Hindrance.P240.ruleChange_rejected : Hindrance.P240.trial.Disagrees Hindrance.P240.ruleChange :=
  Hindrance.P240.trial.reject Hindrance.P240.checked Hindrance.P240.ruleChange rfl

theorem Hindrance.P241.sensitive : Hindrance.P241.trial.Sensitive :=
  Hindrance.P241.trial.change Hindrance.P241.checked 0 1 rfl
def Hindrance.P241.intervention : Trial.Variant := ⟨1,[[1,1,1]]⟩
theorem Hindrance.P241.intervention_rejected : Hindrance.P241.trial.Disagrees Hindrance.P241.intervention :=
  Hindrance.P241.trial.reject Hindrance.P241.checked Hindrance.P241.intervention rfl
def Hindrance.P241.ruleChange : Trial.Variant := ⟨0,[[0,2,0]]⟩
theorem Hindrance.P241.ruleChange_rejected : Hindrance.P241.trial.Disagrees Hindrance.P241.ruleChange :=
  Hindrance.P241.trial.reject Hindrance.P241.checked Hindrance.P241.ruleChange rfl

theorem Hindrance.P242.sensitive : Hindrance.P242.trial.Sensitive :=
  Hindrance.P242.trial.change Hindrance.P242.checked 0 1 rfl
def Hindrance.P242.intervention : Trial.Variant := ⟨0,[[0,2,0]]⟩
theorem Hindrance.P242.intervention_rejected : Hindrance.P242.trial.Disagrees Hindrance.P242.intervention :=
  Hindrance.P242.trial.reject Hindrance.P242.checked Hindrance.P242.intervention rfl
def Hindrance.P242.ruleChange : Trial.Variant := ⟨3,[[1,0,1]]⟩
theorem Hindrance.P242.ruleChange_rejected : Hindrance.P242.trial.Disagrees Hindrance.P242.ruleChange :=
  Hindrance.P242.trial.reject Hindrance.P242.checked Hindrance.P242.ruleChange rfl

theorem Hindrance.P243.sensitive : Hindrance.P243.trial.Sensitive :=
  Hindrance.P243.trial.change Hindrance.P243.checked 0 1 rfl
def Hindrance.P243.intervention : Trial.Variant := ⟨8,[[0,0,1]]⟩
theorem Hindrance.P243.intervention_rejected : Hindrance.P243.trial.Disagrees Hindrance.P243.intervention :=
  Hindrance.P243.trial.reject Hindrance.P243.checked Hindrance.P243.intervention rfl
def Hindrance.P243.ruleChange : Trial.Variant := ⟨0,[[0,0,0]]⟩
theorem Hindrance.P243.ruleChange_rejected : Hindrance.P243.trial.Disagrees Hindrance.P243.ruleChange :=
  Hindrance.P243.trial.reject Hindrance.P243.checked Hindrance.P243.ruleChange rfl

theorem Hindrance.P244.sensitive : Hindrance.P244.trial.Sensitive :=
  Hindrance.P244.trial.change Hindrance.P244.checked 0 1 rfl
def Hindrance.P244.intervention : Trial.Variant := ⟨1,[[0,40,3,2]]⟩
theorem Hindrance.P244.intervention_rejected : Hindrance.P244.trial.Disagrees Hindrance.P244.intervention :=
  Hindrance.P244.trial.reject Hindrance.P244.checked Hindrance.P244.intervention rfl
def Hindrance.P244.ruleChange : Trial.Variant := ⟨3,[[0,40,3,2]]⟩
theorem Hindrance.P244.ruleChange_rejected : Hindrance.P244.trial.Disagrees Hindrance.P244.ruleChange :=
  Hindrance.P244.trial.reject Hindrance.P244.checked Hindrance.P244.ruleChange rfl

theorem Hindrance.P245.sensitive : Hindrance.P245.trial.Sensitive :=
  Hindrance.P245.trial.change Hindrance.P245.checked 0 1 rfl
def Hindrance.P245.intervention : Trial.Variant := ⟨4,[[4,2,1]]⟩
theorem Hindrance.P245.intervention_rejected : Hindrance.P245.trial.Disagrees Hindrance.P245.intervention :=
  Hindrance.P245.trial.reject Hindrance.P245.checked Hindrance.P245.intervention rfl
def Hindrance.P245.ruleChange : Trial.Variant := ⟨0,[[6,0,1]]⟩
theorem Hindrance.P245.ruleChange_rejected : Hindrance.P245.trial.Disagrees Hindrance.P245.ruleChange :=
  Hindrance.P245.trial.reject Hindrance.P245.checked Hindrance.P245.ruleChange rfl

theorem IndemnityCases.P246.sensitive : IndemnityCases.P246.trial.Sensitive :=
  IndemnityCases.P246.trial.change IndemnityCases.P246.checked 0 1 rfl
def IndemnityCases.P246.intervention : Trial.Variant := ⟨0,[[1,40]]⟩
theorem IndemnityCases.P246.intervention_rejected : IndemnityCases.P246.trial.Disagrees IndemnityCases.P246.intervention :=
  IndemnityCases.P246.trial.reject IndemnityCases.P246.checked IndemnityCases.P246.intervention rfl
def IndemnityCases.P246.ruleChange : Trial.Variant := ⟨1,[[1,1]]⟩
theorem IndemnityCases.P246.ruleChange_rejected : IndemnityCases.P246.trial.Disagrees IndemnityCases.P246.ruleChange :=
  IndemnityCases.P246.trial.reject IndemnityCases.P246.checked IndemnityCases.P246.ruleChange rfl

theorem IndemnityCases.P247.sensitive : IndemnityCases.P247.trial.Sensitive :=
  IndemnityCases.P247.trial.change IndemnityCases.P247.checked 1 2 rfl
def IndemnityCases.P247.intervention : Trial.Variant := ⟨2,[[80000,80000,55000,0]]⟩
theorem IndemnityCases.P247.intervention_rejected : IndemnityCases.P247.trial.Disagrees IndemnityCases.P247.intervention :=
  IndemnityCases.P247.trial.reject IndemnityCases.P247.checked IndemnityCases.P247.intervention rfl
def IndemnityCases.P247.ruleChange : Trial.Variant := ⟨2,[[80000,80000,55000,0]]⟩
theorem IndemnityCases.P247.ruleChange_rejected : IndemnityCases.P247.trial.Disagrees IndemnityCases.P247.ruleChange :=
  IndemnityCases.P247.trial.reject IndemnityCases.P247.checked IndemnityCases.P247.ruleChange rfl

theorem IndemnityCases.P248.sensitive : IndemnityCases.P248.trial.Sensitive :=
  IndemnityCases.P248.trial.change IndemnityCases.P248.checked 0 1 rfl
def IndemnityCases.P248.intervention : Trial.Variant := ⟨0,[[0,0,0]]⟩
theorem IndemnityCases.P248.intervention_rejected : IndemnityCases.P248.trial.Disagrees IndemnityCases.P248.intervention :=
  IndemnityCases.P248.trial.reject IndemnityCases.P248.checked IndemnityCases.P248.intervention rfl
def IndemnityCases.P248.ruleChange : Trial.Variant := ⟨0,[[0,0,0]]⟩
theorem IndemnityCases.P248.ruleChange_rejected : IndemnityCases.P248.trial.Disagrees IndemnityCases.P248.ruleChange :=
  IndemnityCases.P248.trial.reject IndemnityCases.P248.checked IndemnityCases.P248.ruleChange rfl

theorem IndemnityCases.P249.sensitive : IndemnityCases.P249.trial.Sensitive :=
  IndemnityCases.P249.trial.change IndemnityCases.P249.checked 0 1 rfl
def IndemnityCases.P249.intervention : Trial.Variant := ⟨5,[[0,0,55000,15000]]⟩
theorem IndemnityCases.P249.intervention_rejected : IndemnityCases.P249.trial.Disagrees IndemnityCases.P249.intervention :=
  IndemnityCases.P249.trial.reject IndemnityCases.P249.checked IndemnityCases.P249.intervention rfl
def IndemnityCases.P249.ruleChange : Trial.Variant := ⟨5,[[0,0,55000,15000]]⟩
theorem IndemnityCases.P249.ruleChange_rejected : IndemnityCases.P249.trial.Disagrees IndemnityCases.P249.ruleChange :=
  IndemnityCases.P249.trial.reject IndemnityCases.P249.checked IndemnityCases.P249.ruleChange rfl

theorem IndemnityCases.P250.sensitive : IndemnityCases.P250.trial.Sensitive :=
  IndemnityCases.P250.trial.change IndemnityCases.P250.checked 0 1 rfl
def IndemnityCases.P250.intervention : Trial.Variant := ⟨0,[[0,0,0]]⟩
theorem IndemnityCases.P250.intervention_rejected : IndemnityCases.P250.trial.Disagrees IndemnityCases.P250.intervention :=
  IndemnityCases.P250.trial.reject IndemnityCases.P250.checked IndemnityCases.P250.intervention rfl
def IndemnityCases.P250.ruleChange : Trial.Variant := ⟨1,[[1,80000,55000]]⟩
theorem IndemnityCases.P250.ruleChange_rejected : IndemnityCases.P250.trial.Disagrees IndemnityCases.P250.ruleChange :=
  IndemnityCases.P250.trial.reject IndemnityCases.P250.checked IndemnityCases.P250.ruleChange rfl

theorem EndBook.P251.sensitive : EndBook.P251.trial.Sensitive :=
  EndBook.P251.trial.change EndBook.P251.checked 0 1 rfl
def EndBook.P251.intervention : Trial.Variant := ⟨1,[[1,40000,80000]]⟩
theorem EndBook.P251.intervention_rejected : EndBook.P251.trial.Disagrees EndBook.P251.intervention :=
  EndBook.P251.trial.reject EndBook.P251.checked EndBook.P251.intervention rfl
def EndBook.P251.ruleChange : Trial.Variant := ⟨0,[[0,0,0]]⟩
theorem EndBook.P251.ruleChange_rejected : EndBook.P251.trial.Disagrees EndBook.P251.ruleChange :=
  EndBook.P251.trial.reject EndBook.P251.checked EndBook.P251.ruleChange rfl

theorem EndBook.P252.sensitive : EndBook.P252.trial.Sensitive :=
  EndBook.P252.trial.change EndBook.P252.checked 0 2 rfl
def EndBook.P252.intervention : Trial.Variant := ⟨2,[[1,13,0,120000]]⟩
theorem EndBook.P252.intervention_rejected : EndBook.P252.trial.Disagrees EndBook.P252.intervention :=
  EndBook.P252.trial.reject EndBook.P252.checked EndBook.P252.intervention rfl
def EndBook.P252.ruleChange : Trial.Variant := ⟨0,[[1,11,0,120000]]⟩
theorem EndBook.P252.ruleChange_rejected : EndBook.P252.trial.Disagrees EndBook.P252.ruleChange :=
  EndBook.P252.trial.reject EndBook.P252.checked EndBook.P252.ruleChange rfl

theorem EndBook.P253.sensitive : EndBook.P253.trial.Sensitive :=
  EndBook.P253.trial.change EndBook.P253.checked 0 5 rfl
def EndBook.P253.intervention : Trial.Variant := ⟨1,[[0,50000,1]]⟩
theorem EndBook.P253.intervention_rejected : EndBook.P253.trial.Disagrees EndBook.P253.intervention :=
  EndBook.P253.trial.reject EndBook.P253.checked EndBook.P253.intervention rfl
def EndBook.P253.ruleChange : Trial.Variant := ⟨4,[[0,50000,1]]⟩
theorem EndBook.P253.ruleChange_rejected : EndBook.P253.trial.Disagrees EndBook.P253.ruleChange :=
  EndBook.P253.trial.reject EndBook.P253.checked EndBook.P253.ruleChange rfl

theorem ProofOfPayment.P254.sensitive : ProofOfPayment.P254.trial.Sensitive :=
  ProofOfPayment.P254.trial.change ProofOfPayment.P254.checked 0 1 rfl
def ProofOfPayment.P254.intervention : Trial.Variant := ⟨4,[[0,20,0,1]]⟩
theorem ProofOfPayment.P254.intervention_rejected : ProofOfPayment.P254.trial.Disagrees ProofOfPayment.P254.intervention :=
  ProofOfPayment.P254.trial.reject ProofOfPayment.P254.checked ProofOfPayment.P254.intervention rfl
def ProofOfPayment.P254.ruleChange : Trial.Variant := ⟨0,[[35,25,0,2]]⟩
theorem ProofOfPayment.P254.ruleChange_rejected : ProofOfPayment.P254.trial.Disagrees ProofOfPayment.P254.ruleChange :=
  ProofOfPayment.P254.trial.reject ProofOfPayment.P254.checked ProofOfPayment.P254.ruleChange rfl

theorem ProofOfPayment.P255.sensitive : ProofOfPayment.P255.trial.Sensitive :=
  ProofOfPayment.P255.trial.change ProofOfPayment.P255.checked 0 1 rfl
def ProofOfPayment.P255.intervention : Trial.Variant := ⟨1,[[90000,0,30000,30000]]⟩
theorem ProofOfPayment.P255.intervention_rejected : ProofOfPayment.P255.trial.Disagrees ProofOfPayment.P255.intervention :=
  ProofOfPayment.P255.trial.reject ProofOfPayment.P255.checked ProofOfPayment.P255.intervention rfl
def ProofOfPayment.P255.ruleChange : Trial.Variant := ⟨0,[[90000,30000,30000,30000]]⟩
theorem ProofOfPayment.P255.ruleChange_rejected : ProofOfPayment.P255.trial.Disagrees ProofOfPayment.P255.ruleChange :=
  ProofOfPayment.P255.trial.reject ProofOfPayment.P255.checked ProofOfPayment.P255.ruleChange rfl

theorem ProofOfPayment.P256.sensitive : ProofOfPayment.P256.trial.Sensitive :=
  ProofOfPayment.P256.trial.change ProofOfPayment.P256.checked 1 2 rfl
def ProofOfPayment.P256.intervention : Trial.Variant := ⟨0,[[14,0,0,90000,0]]⟩
theorem ProofOfPayment.P256.intervention_rejected : ProofOfPayment.P256.trial.Disagrees ProofOfPayment.P256.intervention :=
  ProofOfPayment.P256.trial.reject ProofOfPayment.P256.checked ProofOfPayment.P256.intervention rfl
def ProofOfPayment.P256.ruleChange : Trial.Variant := ⟨0,[[14,0,0,90000,0]]⟩
theorem ProofOfPayment.P256.ruleChange_rejected : ProofOfPayment.P256.trial.Disagrees ProofOfPayment.P256.ruleChange :=
  ProofOfPayment.P256.trial.reject ProofOfPayment.P256.checked ProofOfPayment.P256.ruleChange rfl

theorem Transfer.P257.sensitive : Transfer.P257.trial.Sensitive :=
  Transfer.P257.trial.change Transfer.P257.checked 0 1 rfl
def Transfer.P257.intervention : Trial.Variant := ⟨0,[[1,60,50,30,10,0,40,1,2]]⟩
theorem Transfer.P257.intervention_rejected : Transfer.P257.trial.Disagrees Transfer.P257.intervention :=
  Transfer.P257.trial.reject Transfer.P257.checked Transfer.P257.intervention rfl
def Transfer.P257.ruleChange : Trial.Variant := ⟨0,[[1,60,50,30,10,0,40,1,2]]⟩
theorem Transfer.P257.ruleChange_rejected : Transfer.P257.trial.Disagrees Transfer.P257.ruleChange :=
  Transfer.P257.trial.reject Transfer.P257.checked Transfer.P257.ruleChange rfl

theorem Veto.P258.sensitive : Veto.P258.trial.Sensitive :=
  Veto.P258.trial.change Veto.P258.checked 0 3 rfl
def Veto.P258.intervention : Trial.Variant := ⟨0,[[2,70000,90000,0],[2,0,20000,70000]]⟩
theorem Veto.P258.intervention_rejected : Veto.P258.trial.Disagrees Veto.P258.intervention :=
  Veto.P258.trial.reject Veto.P258.checked Veto.P258.intervention rfl
def Veto.P258.ruleChange : Trial.Variant := ⟨3,[[1,0,20000,70000]]⟩
theorem Veto.P258.ruleChange_rejected : Veto.P258.trial.Disagrees Veto.P258.ruleChange :=
  Veto.P258.trial.reject Veto.P258.checked Veto.P258.ruleChange rfl

theorem Transfer.P259.sensitive : Transfer.P259.trial.Sensitive :=
  Transfer.P259.trial.change Transfer.P259.checked 0 2 rfl
def Transfer.P259.intervention : Trial.Variant := ⟨18,[[1,60,40,30,20,10,50,1,2]]⟩
theorem Transfer.P259.intervention_rejected : Transfer.P259.trial.Disagrees Transfer.P259.intervention :=
  Transfer.P259.trial.reject Transfer.P259.checked Transfer.P259.intervention rfl
def Transfer.P259.ruleChange : Trial.Variant := ⟨13,[[1,60,40,30,20,10,50,1,2]]⟩
theorem Transfer.P259.ruleChange_rejected : Transfer.P259.trial.Disagrees Transfer.P259.ruleChange :=
  Transfer.P259.trial.reject Transfer.P259.checked Transfer.P259.ruleChange rfl

theorem Veto.P260.sensitive : Veto.P260.trial.Sensitive :=
  Veto.P260.trial.change Veto.P260.checked 0 1 rfl
def Veto.P260.intervention : Trial.Variant := ⟨1,[[0,25000,75000,1]]⟩
theorem Veto.P260.intervention_rejected : Veto.P260.trial.Disagrees Veto.P260.intervention :=
  Veto.P260.trial.reject Veto.P260.checked Veto.P260.intervention rfl
def Veto.P260.ruleChange : Trial.Variant := ⟨2,[[0,0,100000,2]]⟩
theorem Veto.P260.ruleChange_rejected : Veto.P260.trial.Disagrees Veto.P260.ruleChange :=
  Veto.P260.trial.reject Veto.P260.checked Veto.P260.ruleChange rfl

theorem RepairDebt.P261.sensitive : RepairDebt.P261.trial.Sensitive :=
  RepairDebt.P261.trial.change RepairDebt.P261.checked 0 4 rfl
def RepairDebt.P261.intervention : Trial.Variant := ⟨4,[[1,0,80000,1,0,11000]]⟩
theorem RepairDebt.P261.intervention_rejected : RepairDebt.P261.trial.Disagrees RepairDebt.P261.intervention :=
  RepairDebt.P261.trial.reject RepairDebt.P261.checked RepairDebt.P261.intervention rfl
def RepairDebt.P261.ruleChange : Trial.Variant := ⟨4,[[1,0,80000,1,0,11000]]⟩
theorem RepairDebt.P261.ruleChange_rejected : RepairDebt.P261.trial.Disagrees RepairDebt.P261.ruleChange :=
  RepairDebt.P261.trial.reject RepairDebt.P261.checked RepairDebt.P261.ruleChange rfl

theorem RepairDebt.P262.sensitive : RepairDebt.P262.trial.Sensitive :=
  RepairDebt.P262.trial.change RepairDebt.P262.checked 0 1 rfl
def RepairDebt.P262.intervention : Trial.Variant := ⟨2,[[1,30000,0,0]]⟩
theorem RepairDebt.P262.intervention_rejected : RepairDebt.P262.trial.Disagrees RepairDebt.P262.intervention :=
  RepairDebt.P262.trial.reject RepairDebt.P262.checked RepairDebt.P262.intervention rfl
def RepairDebt.P262.ruleChange : Trial.Variant := ⟨2,[[1,30000,0,0]]⟩
theorem RepairDebt.P262.ruleChange_rejected : RepairDebt.P262.trial.Disagrees RepairDebt.P262.ruleChange :=
  RepairDebt.P262.trial.reject RepairDebt.P262.checked RepairDebt.P262.ruleChange rfl

theorem Waiver.P263.sensitive : Waiver.P263.trial.Sensitive :=
  Waiver.P263.trial.change Waiver.P263.checked 0 1 rfl
def Waiver.P263.intervention : Trial.Variant := ⟨0,[[0,1,0,0,25000]]⟩
theorem Waiver.P263.intervention_rejected : Waiver.P263.trial.Disagrees Waiver.P263.intervention :=
  Waiver.P263.trial.reject Waiver.P263.checked Waiver.P263.intervention rfl
def Waiver.P263.ruleChange : Trial.Variant := ⟨0,[[0,1,0,0,25000]]⟩
theorem Waiver.P263.ruleChange_rejected : Waiver.P263.trial.Disagrees Waiver.P263.ruleChange :=
  Waiver.P263.trial.reject Waiver.P263.checked Waiver.P263.ruleChange rfl

theorem Waiver.P264.sensitive : Waiver.P264.trial.Sensitive :=
  Waiver.P264.trial.change Waiver.P264.checked 3 4 rfl
def Waiver.P264.intervention : Trial.Variant := ⟨4,[[3,0,100000,12000,0,100000,12000]]⟩
theorem Waiver.P264.intervention_rejected : Waiver.P264.trial.Disagrees Waiver.P264.intervention :=
  Waiver.P264.trial.reject Waiver.P264.checked Waiver.P264.intervention rfl
def Waiver.P264.ruleChange : Trial.Variant := ⟨4,[[3,0,100000,12000,0,100000,12000]]⟩
theorem Waiver.P264.ruleChange_rejected : Waiver.P264.trial.Disagrees Waiver.P264.ruleChange :=
  Waiver.P264.trial.reject Waiver.P264.checked Waiver.P264.ruleChange rfl

theorem CanvasLoss.P265.sensitive : CanvasLoss.P265.trial.Sensitive :=
  CanvasLoss.P265.trial.change CanvasLoss.P265.checked 0 3 rfl
def CanvasLoss.P265.intervention : Trial.Variant := ⟨0,[[0,0,0]]⟩
theorem CanvasLoss.P265.intervention_rejected : CanvasLoss.P265.trial.Disagrees CanvasLoss.P265.intervention :=
  CanvasLoss.P265.trial.reject CanvasLoss.P265.checked CanvasLoss.P265.intervention rfl
def CanvasLoss.P265.ruleChange : Trial.Variant := ⟨0,[[0,0,0]]⟩
theorem CanvasLoss.P265.ruleChange_rejected : CanvasLoss.P265.trial.Disagrees CanvasLoss.P265.ruleChange :=
  CanvasLoss.P265.trial.reject CanvasLoss.P265.checked CanvasLoss.P265.ruleChange rfl

theorem CanvasLoss.P266.sensitive : CanvasLoss.P266.trial.Sensitive :=
  CanvasLoss.P266.trial.change CanvasLoss.P266.checked 0 1 rfl
def CanvasLoss.P266.intervention : Trial.Variant := ⟨0,[[0,0,0,0,120000,0]]⟩
theorem CanvasLoss.P266.intervention_rejected : CanvasLoss.P266.trial.Disagrees CanvasLoss.P266.intervention :=
  CanvasLoss.P266.trial.reject CanvasLoss.P266.checked CanvasLoss.P266.intervention rfl
def CanvasLoss.P266.ruleChange : Trial.Variant := ⟨5,[[0,0,0,0,120000,0]]⟩
theorem CanvasLoss.P266.ruleChange_rejected : CanvasLoss.P266.trial.Disagrees CanvasLoss.P266.ruleChange :=
  CanvasLoss.P266.trial.reject CanvasLoss.P266.checked CanvasLoss.P266.ruleChange rfl

theorem ExportBan.P267.sensitive : ExportBan.P267.trial.Sensitive :=
  ExportBan.P267.trial.change ExportBan.P267.checked 0 1 rfl
def ExportBan.P267.intervention : Trial.Variant := ⟨0,[[0,1,1]]⟩
theorem ExportBan.P267.intervention_rejected : ExportBan.P267.trial.Disagrees ExportBan.P267.intervention :=
  ExportBan.P267.trial.reject ExportBan.P267.checked ExportBan.P267.intervention rfl
def ExportBan.P267.ruleChange : Trial.Variant := ⟨0,[[0,1,1]]⟩
theorem ExportBan.P267.ruleChange_rejected : ExportBan.P267.trial.Disagrees ExportBan.P267.ruleChange :=
  ExportBan.P267.trial.reject ExportBan.P267.checked ExportBan.P267.ruleChange rfl

theorem ExportBan.P268.sensitive : ExportBan.P268.trial.Sensitive :=
  ExportBan.P268.trial.change ExportBan.P268.checked 0 1 rfl
def ExportBan.P268.intervention : Trial.Variant := ⟨0,[[0,0,1,1]]⟩
theorem ExportBan.P268.intervention_rejected : ExportBan.P268.trial.Disagrees ExportBan.P268.intervention :=
  ExportBan.P268.trial.reject ExportBan.P268.checked ExportBan.P268.intervention rfl
def ExportBan.P268.ruleChange : Trial.Variant := ⟨0,[[0,0,1,1]]⟩
theorem ExportBan.P268.ruleChange_rejected : ExportBan.P268.trial.Disagrees ExportBan.P268.ruleChange :=
  ExportBan.P268.trial.reject ExportBan.P268.checked ExportBan.P268.ruleChange rfl

theorem ExportBan.P269.sensitive : ExportBan.P269.trial.Sensitive :=
  ExportBan.P269.trial.change ExportBan.P269.checked 0 2 rfl
def ExportBan.P269.intervention : Trial.Variant := ⟨0,[[4,5,1]]⟩
theorem ExportBan.P269.intervention_rejected : ExportBan.P269.trial.Disagrees ExportBan.P269.intervention :=
  ExportBan.P269.trial.reject ExportBan.P269.checked ExportBan.P269.intervention rfl
def ExportBan.P269.ruleChange : Trial.Variant := ⟨5,[[2,5,5]]⟩
theorem ExportBan.P269.ruleChange_rejected : ExportBan.P269.trial.Disagrees ExportBan.P269.ruleChange :=
  ExportBan.P269.trial.reject ExportBan.P269.checked ExportBan.P269.ruleChange rfl

theorem RemainingPart.P270.sensitive : RemainingPart.P270.trial.Sensitive :=
  RemainingPart.P270.trial.change RemainingPart.P270.checked 0 1 rfl
def RemainingPart.P270.intervention : Trial.Variant := ⟨2,[[2,0,0,8]]⟩
theorem RemainingPart.P270.intervention_rejected : RemainingPart.P270.trial.Disagrees RemainingPart.P270.intervention :=
  RemainingPart.P270.trial.reject RemainingPart.P270.checked RemainingPart.P270.intervention rfl
def RemainingPart.P270.ruleChange : Trial.Variant := ⟨0,[[2,0,0,8]]⟩
theorem RemainingPart.P270.ruleChange_rejected : RemainingPart.P270.trial.Disagrees RemainingPart.P270.ruleChange :=
  RemainingPart.P270.trial.reject RemainingPart.P270.checked RemainingPart.P270.ruleChange rfl

theorem RemainingPart.P271.sensitive : RemainingPart.P271.trial.Sensitive :=
  RemainingPart.P271.trial.change RemainingPart.P271.checked 0 1 rfl
def RemainingPart.P271.intervention : Trial.Variant := ⟨0,[[1,1,16,0,0]]⟩
theorem RemainingPart.P271.intervention_rejected : RemainingPart.P271.trial.Disagrees RemainingPart.P271.intervention :=
  RemainingPart.P271.trial.reject RemainingPart.P271.checked RemainingPart.P271.intervention rfl
def RemainingPart.P271.ruleChange : Trial.Variant := ⟨0,[[1,1,16,0,0]]⟩
theorem RemainingPart.P271.ruleChange_rejected : RemainingPart.P271.trial.Disagrees RemainingPart.P271.ruleChange :=
  RemainingPart.P271.trial.reject RemainingPart.P271.checked RemainingPart.P271.ruleChange rfl

theorem RemainingPart.P272.sensitive : RemainingPart.P272.trial.Sensitive :=
  RemainingPart.P272.trial.change RemainingPart.P272.checked 1 2 rfl
def RemainingPart.P272.intervention : Trial.Variant := ⟨2,[[1,0,8]]⟩
theorem RemainingPart.P272.intervention_rejected : RemainingPart.P272.trial.Disagrees RemainingPart.P272.intervention :=
  RemainingPart.P272.trial.reject RemainingPart.P272.checked RemainingPart.P272.intervention rfl
def RemainingPart.P272.ruleChange : Trial.Variant := ⟨5,[[1,0,8]]⟩
theorem RemainingPart.P272.ruleChange_rejected : RemainingPart.P272.trial.Disagrees RemainingPart.P272.ruleChange :=
  RemainingPart.P272.trial.reject RemainingPart.P272.checked RemainingPart.P272.ruleChange rfl


noncomputable def portion1 : List Certificate :=
  [⟨"1.1/1",Conduct.P001.trial,Conduct.P001.verified,Conduct.P001.sensitive,Conduct.P001.intervention,Conduct.P001.ruleChange,Conduct.P001.intervention_rejected,Conduct.P001.ruleChange_rejected⟩,
   ⟨"1.1/2",Conduct.P002.trial,Conduct.P002.verified,Conduct.P002.sensitive,Conduct.P002.intervention,Conduct.P002.ruleChange,Conduct.P002.intervention_rejected,Conduct.P002.ruleChange_rejected⟩,
   ⟨"1.1/3",Conduct.P003.trial,Conduct.P003.verified,Conduct.P003.sensitive,Conduct.P003.intervention,Conduct.P003.ruleChange,Conduct.P003.intervention_rejected,Conduct.P003.ruleChange_rejected⟩,
   ⟨"1.2/1",Priority.P004.trial,Priority.P004.verified,Priority.P004.sensitive,Priority.P004.intervention,Priority.P004.ruleChange,Priority.P004.intervention_rejected,Priority.P004.ruleChange_rejected⟩,
   ⟨"1.2/2",Priority.P005.trial,Priority.P005.verified,Priority.P005.sensitive,Priority.P005.intervention,Priority.P005.ruleChange,Priority.P005.intervention_rejected,Priority.P005.ruleChange_rejected⟩,
   ⟨"1.2/3",Priority.P006.trial,Priority.P006.verified,Priority.P006.sensitive,Priority.P006.intervention,Priority.P006.ruleChange,Priority.P006.intervention_rejected,Priority.P006.ruleChange_rejected⟩,
   ⟨"1.3/1",Persons.P007.trial,Persons.P007.verified,Persons.P007.sensitive,Persons.P007.intervention,Persons.P007.ruleChange,Persons.P007.intervention_rejected,Persons.P007.ruleChange_rejected⟩,
   ⟨"1.3/2",Persons.P008.trial,Persons.P008.verified,Persons.P008.sensitive,Persons.P008.intervention,Persons.P008.ruleChange,Persons.P008.intervention_rejected,Persons.P008.ruleChange_rejected⟩,
   ⟨"1.3/3",Persons.P009.trial,Persons.P009.verified,Persons.P009.sensitive,Persons.P009.intervention,Persons.P009.ruleChange,Persons.P009.intervention_rejected,Persons.P009.ruleChange_rejected⟩,
   ⟨"1.4/1",Election.P010.trial,Election.P010.verified,Election.P010.sensitive,Election.P010.intervention,Election.P010.ruleChange,Election.P010.intervention_rejected,Election.P010.ruleChange_rejected⟩,
   ⟨"1.4/2",Election.P011.trial,Election.P011.verified,Election.P011.sensitive,Election.P011.intervention,Election.P011.ruleChange,Election.P011.intervention_rejected,Election.P011.ruleChange_rejected⟩,
   ⟨"1.5/§",Election.P012.trial,Election.P012.verified,Election.P012.sensitive,Election.P012.intervention,Election.P012.ruleChange,Election.P012.intervention_rejected,Election.P012.ruleChange_rejected⟩]

noncomputable def portion2 : List Certificate :=
  [⟨"1.6/1",Repair.P013.trial,Repair.P013.verified,Repair.P013.sensitive,Repair.P013.intervention,Repair.P013.ruleChange,Repair.P013.intervention_rejected,Repair.P013.ruleChange_rejected⟩,
   ⟨"1.6/2",Repair.P014.trial,Repair.P014.verified,Repair.P014.sensitive,Repair.P014.intervention,Repair.P014.ruleChange,Repair.P014.intervention_rejected,Repair.P014.ruleChange_rejected⟩,
   ⟨"2.1/§",Ranks.P015.trial,Ranks.P015.verified,Ranks.P015.sensitive,Ranks.P015.intervention,Ranks.P015.ruleChange,Ranks.P015.intervention_rejected,Ranks.P015.ruleChange_rejected⟩,
   ⟨"2.2/1",Ranks.P016.trial,Ranks.P016.verified,Ranks.P016.sensitive,Ranks.P016.intervention,Ranks.P016.ruleChange,Ranks.P016.intervention_rejected,Ranks.P016.ruleChange_rejected⟩,
   ⟨"2.2/2",Ranks.P017.trial,Ranks.P017.verified,Ranks.P017.sensitive,Ranks.P017.intervention,Ranks.P017.ruleChange,Ranks.P017.intervention_rejected,Ranks.P017.ruleChange_rejected⟩,
   ⟨"2.2/3",Ranks.P018.trial,Ranks.P018.verified,Ranks.P018.sensitive,Ranks.P018.intervention,Ranks.P018.ruleChange,Ranks.P018.intervention_rejected,Ranks.P018.ruleChange_rejected⟩,
   ⟨"2.3/§",Costs.P019.trial,Costs.P019.verified,Costs.P019.sensitive,Costs.P019.intervention,Costs.P019.ruleChange,Costs.P019.intervention_rejected,Costs.P019.ruleChange_rejected⟩,
   ⟨"2.4/1",Terms.P020.trial,Terms.P020.verified,Terms.P020.sensitive,Terms.P020.intervention,Terms.P020.ruleChange,Terms.P020.intervention_rejected,Terms.P020.ruleChange_rejected⟩,
   ⟨"2.4/2",Terms.P021.trial,Terms.P021.verified,Terms.P021.sensitive,Terms.P021.intervention,Terms.P021.ruleChange,Terms.P021.intervention_rejected,Terms.P021.ruleChange_rejected⟩,
   ⟨"2.4/3",Terms.P022.trial,Terms.P022.verified,Terms.P022.sensitive,Terms.P022.intervention,Terms.P022.ruleChange,Terms.P022.intervention_rejected,Terms.P022.ruleChange_rejected⟩,
   ⟨"2.5/§",Terms.P023.trial,Terms.P023.verified,Terms.P023.sensitive,Terms.P023.intervention,Terms.P023.ruleChange,Terms.P023.intervention_rejected,Terms.P023.ruleChange_rejected⟩,
   ⟨"2.6/1",Receipt.P024.trial,Receipt.P024.verified,Receipt.P024.sensitive,Receipt.P024.intervention,Receipt.P024.ruleChange,Receipt.P024.intervention_rejected,Receipt.P024.ruleChange_rejected⟩]

noncomputable def portion3 : List Certificate :=
  [⟨"2.6/2",Receipt.P025.trial,Receipt.P025.verified,Receipt.P025.sensitive,Receipt.P025.intervention,Receipt.P025.ruleChange,Receipt.P025.intervention_rejected,Receipt.P025.ruleChange_rejected⟩,
   ⟨"2.7/1",Payer.P026.trial,Payer.P026.verified,Payer.P026.sensitive,Payer.P026.intervention,Payer.P026.ruleChange,Payer.P026.intervention_rejected,Payer.P026.ruleChange_rejected⟩,
   ⟨"2.7/2",Payer.P027.trial,Payer.P027.verified,Payer.P027.sensitive,Payer.P027.intervention,Payer.P027.ruleChange,Payer.P027.intervention_rejected,Payer.P027.ruleChange_rejected⟩,
   ⟨"2.7/3",Payer.P028.trial,Payer.P028.verified,Payer.P028.sensitive,Payer.P028.intervention,Payer.P028.ruleChange,Payer.P028.intervention_rejected,Payer.P028.ruleChange_rejected⟩,
   ⟨"2.7/4",Payer.P029.trial,Payer.P029.verified,Payer.P029.sensitive,Payer.P029.intervention,Payer.P029.ruleChange,Payer.P029.intervention_rejected,Payer.P029.ruleChange_rejected⟩,
   ⟨"2.7/5",Payer.P030.trial,Payer.P030.verified,Payer.P030.sensitive,Payer.P030.intervention,Payer.P030.ruleChange,Payer.P030.intervention_rejected,Payer.P030.ruleChange_rejected⟩,
   ⟨"2.7/6",Payer.P031.trial,Payer.P031.verified,Payer.P031.sensitive,Payer.P031.intervention,Payer.P031.ruleChange,Payer.P031.intervention_rejected,Payer.P031.ruleChange_rejected⟩,
   ⟨"2.8/1",Maturity.P032.trial,Maturity.P032.verified,Maturity.P032.sensitive,Maturity.P032.intervention,Maturity.P032.ruleChange,Maturity.P032.intervention_rejected,Maturity.P032.ruleChange_rejected⟩,
   ⟨"2.8/2",Maturity.P033.trial,Maturity.P033.verified,Maturity.P033.sensitive,Maturity.P033.intervention,Maturity.P033.ruleChange,Maturity.P033.intervention_rejected,Maturity.P033.ruleChange_rejected⟩,
   ⟨"2.9/§",Maturity.P034.trial,Maturity.P034.verified,Maturity.P034.sensitive,Maturity.P034.intervention,Maturity.P034.ruleChange,Maturity.P034.intervention_rejected,Maturity.P034.ruleChange_rejected⟩,
   ⟨"2.10/1",Location.P035.trial,Location.P035.verified,Location.P035.sensitive,Location.P035.intervention,Location.P035.ruleChange,Location.P035.intervention_rejected,Location.P035.ruleChange_rejected⟩,
   ⟨"2.10/1/1",Location.P036.trial,Location.P036.verified,Location.P036.sensitive,Location.P036.intervention,Location.P036.ruleChange,Location.P036.intervention_rejected,Location.P036.ruleChange_rejected⟩]

noncomputable def portion4 : List Certificate :=
  [⟨"2.10/1/2",Location.P037.trial,Location.P037.verified,Location.P037.sensitive,Location.P037.intervention,Location.P037.ruleChange,Location.P037.intervention_rejected,Location.P037.ruleChange_rejected⟩,
   ⟨"2.10/1/3",Location.P038.trial,Location.P038.verified,Location.P038.sensitive,Location.P038.intervention,Location.P038.ruleChange,Location.P038.intervention_rejected,Location.P038.ruleChange_rejected⟩,
   ⟨"2.10/1/4",Location.P039.trial,Location.P039.verified,Location.P039.sensitive,Location.P039.intervention,Location.P039.ruleChange,Location.P039.intervention_rejected,Location.P039.ruleChange_rejected⟩,
   ⟨"2.10/1/5",Location.P040.trial,Location.P040.verified,Location.P040.sensitive,Location.P040.intervention,Location.P040.ruleChange,Location.P040.intervention_rejected,Location.P040.ruleChange_rejected⟩,
   ⟨"2.10/1/6",Location.P041.trial,Location.P041.verified,Location.P041.sensitive,Location.P041.intervention,Location.P041.ruleChange,Location.P041.intervention_rejected,Location.P041.ruleChange_rejected⟩,
   ⟨"2.10/2",Location.P042.trial,Location.P042.verified,Location.P042.sensitive,Location.P042.intervention,Location.P042.ruleChange,Location.P042.intervention_rejected,Location.P042.ruleChange_rejected⟩,
   ⟨"2.11/1",Currency.P043.trial,Currency.P043.verified,Currency.P043.sensitive,Currency.P043.intervention,Currency.P043.ruleChange,Currency.P043.intervention_rejected,Currency.P043.ruleChange_rejected⟩,
   ⟨"2.11/2",Currency.P044.trial,Currency.P044.verified,Currency.P044.sensitive,Currency.P044.intervention,Currency.P044.ruleChange,Currency.P044.intervention_rejected,Currency.P044.ruleChange_rejected⟩,
   ⟨"2.11/3",Currency.P045.trial,Currency.P045.verified,Currency.P045.sensitive,Currency.P045.intervention,Currency.P045.ruleChange,Currency.P045.intervention_rejected,Currency.P045.ruleChange_rejected⟩,
   ⟨"2.12/1",Service.P046.trial,Service.P046.verified,Service.P046.sensitive,Service.P046.intervention,Service.P046.ruleChange,Service.P046.intervention_rejected,Service.P046.ruleChange_rejected⟩,
   ⟨"2.12/2",Service.P047.trial,Service.P047.verified,Service.P047.sensitive,Service.P047.intervention,Service.P047.ruleChange,Service.P047.intervention_rejected,Service.P047.ruleChange_rejected⟩,
   ⟨"2.13/§",Service.P048.trial,Service.P048.verified,Service.P048.sensitive,Service.P048.intervention,Service.P048.ruleChange,Service.P048.intervention_rejected,Service.P048.ruleChange_rejected⟩]

noncomputable def portion5 : List Certificate :=
  [⟨"2.14/§",Service.P049.trial,Service.P049.verified,Service.P049.sensitive,Service.P049.intervention,Service.P049.ruleChange,Service.P049.intervention_rejected,Service.P049.ruleChange_rejected⟩,
   ⟨"2.15/1",Allocation.P050.trial,Allocation.P050.verified,Allocation.P050.sensitive,Allocation.P050.intervention,Allocation.P050.ruleChange,Allocation.P050.intervention_rejected,Allocation.P050.ruleChange_rejected⟩,
   ⟨"2.15/2",Allocation.P051.trial,Allocation.P051.verified,Allocation.P051.sensitive,Allocation.P051.intervention,Allocation.P051.ruleChange,Allocation.P051.intervention_rejected,Allocation.P051.ruleChange_rejected⟩,
   ⟨"2.15/3",Allocation.P052.trial,Allocation.P052.verified,Allocation.P052.sensitive,Allocation.P052.intervention,Allocation.P052.ruleChange,Allocation.P052.intervention_rejected,Allocation.P052.ruleChange_rejected⟩,
   ⟨"2.16/1",Selection.P053.trial,Selection.P053.verified,Selection.P053.sensitive,Selection.P053.intervention,Selection.P053.ruleChange,Selection.P053.intervention_rejected,Selection.P053.ruleChange_rejected⟩,
   ⟨"2.16/2",Selection.P054.trial,Selection.P054.verified,Selection.P054.sensitive,Selection.P054.intervention,Selection.P054.ruleChange,Selection.P054.intervention_rejected,Selection.P054.ruleChange_rejected⟩,
   ⟨"2.17/1",Selection.P055.trial,Selection.P055.verified,Selection.P055.sensitive,Selection.P055.intervention,Selection.P055.ruleChange,Selection.P055.intervention_rejected,Selection.P055.ruleChange_rejected⟩,
   ⟨"2.17/2",Selection.P056.trial,Selection.P056.verified,Selection.P056.sensitive,Selection.P056.intervention,Selection.P056.ruleChange,Selection.P056.intervention_rejected,Selection.P056.ruleChange_rejected⟩,
   ⟨"2.18/§",Fractions.P057.trial,Fractions.P057.verified,Fractions.P057.sensitive,Fractions.P057.intervention,Fractions.P057.ruleChange,Fractions.P057.intervention_rejected,Fractions.P057.ruleChange_rejected⟩,
   ⟨"2.19/1",Fractions.P058.trial,Fractions.P058.verified,Fractions.P058.sensitive,Fractions.P058.intervention,Fractions.P058.ruleChange,Fractions.P058.intervention_rejected,Fractions.P058.ruleChange_rejected⟩,
   ⟨"2.19/2",Fractions.P059.trial,Fractions.P059.verified,Fractions.P059.sensitive,Fractions.P059.intervention,Fractions.P059.ruleChange,Fractions.P059.intervention_rejected,Fractions.P059.ruleChange_rejected⟩,
   ⟨"2.20/1",Demand.P060.trial,Demand.P060.verified,Demand.P060.sensitive,Demand.P060.intervention,Demand.P060.ruleChange,Demand.P060.intervention_rejected,Demand.P060.ruleChange_rejected⟩]

noncomputable def portion6 : List Certificate :=
  [⟨"2.20/2",Demand.P061.trial,Demand.P061.verified,Demand.P061.sensitive,Demand.P061.intervention,Demand.P061.ruleChange,Demand.P061.intervention_rejected,Demand.P061.ruleChange_rejected⟩,
   ⟨"2.21/§",Demand.P062.trial,Demand.P062.verified,Demand.P062.sensitive,Demand.P062.intervention,Demand.P062.ruleChange,Demand.P062.intervention_rejected,Demand.P062.ruleChange_rejected⟩,
   ⟨"2.22/1",Recourse.P063.trial,Recourse.P063.verified,Recourse.P063.sensitive,Recourse.P063.intervention,Recourse.P063.ruleChange,Recourse.P063.intervention_rejected,Recourse.P063.ruleChange_rejected⟩,
   ⟨"2.22/2",Recourse.P064.trial,Recourse.P064.verified,Recourse.P064.sensitive,Recourse.P064.intervention,Recourse.P064.ruleChange,Recourse.P064.intervention_rejected,Recourse.P064.ruleChange_rejected⟩,
   ⟨"2.22/3",Recourse.P065.trial,Recourse.P065.verified,Recourse.P065.sensitive,Recourse.P065.intervention,Recourse.P065.ruleChange,Recourse.P065.intervention_rejected,Recourse.P065.ruleChange_rejected⟩,
   ⟨"2.23/1",Claimants.P066.trial,Claimants.P066.verified,Claimants.P066.sensitive,Claimants.P066.intervention,Claimants.P066.ruleChange,Claimants.P066.intervention_rejected,Claimants.P066.ruleChange_rejected⟩,
   ⟨"2.23/2",Claimants.P067.trial,Claimants.P067.verified,Claimants.P067.sensitive,Claimants.P067.intervention,Claimants.P067.ruleChange,Claimants.P067.intervention_rejected,Claimants.P067.ruleChange_rejected⟩,
   ⟨"2.23/3",Claimants.P068.trial,Claimants.P068.verified,Claimants.P068.sensitive,Claimants.P068.intervention,Claimants.P068.ruleChange,Claimants.P068.intervention_rejected,Claimants.P068.ruleChange_rejected⟩,
   ⟨"2.23/4",Claimants.P069.trial,Claimants.P069.verified,Claimants.P069.sensitive,Claimants.P069.intervention,Claimants.P069.ruleChange,Claimants.P069.intervention_rejected,Claimants.P069.ruleChange_rejected⟩,
   ⟨"2.24/1",DepositRoute.P070.trial,DepositRoute.P070.verified,DepositRoute.P070.sensitive,DepositRoute.P070.intervention,DepositRoute.P070.ruleChange,DepositRoute.P070.intervention_rejected,DepositRoute.P070.ruleChange_rejected⟩,
   ⟨"2.24/1/1",DepositRoute.P071.trial,DepositRoute.P071.verified,DepositRoute.P071.sensitive,DepositRoute.P071.intervention,DepositRoute.P071.ruleChange,DepositRoute.P071.intervention_rejected,DepositRoute.P071.ruleChange_rejected⟩,
   ⟨"2.24/1/2",DepositRoute.P072.trial,DepositRoute.P072.verified,DepositRoute.P072.sensitive,DepositRoute.P072.intervention,DepositRoute.P072.ruleChange,DepositRoute.P072.intervention_rejected,DepositRoute.P072.ruleChange_rejected⟩]

noncomputable def portion7 : List Certificate :=
  [⟨"2.24/1/3",DepositRoute.P073.trial,DepositRoute.P073.verified,DepositRoute.P073.sensitive,DepositRoute.P073.intervention,DepositRoute.P073.ruleChange,DepositRoute.P073.intervention_rejected,DepositRoute.P073.ruleChange_rejected⟩,
   ⟨"2.24/1/4",DepositRoute.P074.trial,DepositRoute.P074.verified,DepositRoute.P074.sensitive,DepositRoute.P074.intervention,DepositRoute.P074.ruleChange,DepositRoute.P074.intervention_rejected,DepositRoute.P074.ruleChange_rejected⟩,
   ⟨"2.24/1.1",DepositRoute.P075.trial,DepositRoute.P075.verified,DepositRoute.P075.sensitive,DepositRoute.P075.intervention,DepositRoute.P075.ruleChange,DepositRoute.P075.intervention_rejected,DepositRoute.P075.ruleChange_rejected⟩,
   ⟨"2.24/2",DepositAfter.P076.trial,DepositAfter.P076.verified,DepositAfter.P076.sensitive,DepositAfter.P076.intervention,DepositAfter.P076.ruleChange,DepositAfter.P076.intervention_rejected,DepositAfter.P076.ruleChange_rejected⟩,
   ⟨"2.24/3",DepositAfter.P077.trial,DepositAfter.P077.verified,DepositAfter.P077.sensitive,DepositAfter.P077.intervention,DepositAfter.P077.ruleChange,DepositAfter.P077.intervention_rejected,DepositAfter.P077.ruleChange_rejected⟩,
   ⟨"2.25/§",Exchange.P078.trial,Exchange.P078.verified,Exchange.P078.sensitive,Exchange.P078.intervention,Exchange.P078.ruleChange,Exchange.P078.intervention_rejected,Exchange.P078.ruleChange_rejected⟩,
   ⟨"2.26/1",Exchange.P079.trial,Exchange.P079.verified,Exchange.P079.sensitive,Exchange.P079.intervention,Exchange.P079.ruleChange,Exchange.P079.intervention_rejected,Exchange.P079.ruleChange_rejected⟩,
   ⟨"2.26/2",Exchange.P080.trial,Exchange.P080.verified,Exchange.P080.sensitive,Exchange.P080.intervention,Exchange.P080.ruleChange,Exchange.P080.intervention_rejected,Exchange.P080.ruleChange_rejected⟩,
   ⟨"2.26/3",Exchange.P081.trial,Exchange.P081.verified,Exchange.P081.sensitive,Exchange.P081.intervention,Exchange.P081.ruleChange,Exchange.P081.intervention_rejected,Exchange.P081.ruleChange_rejected⟩,
   ⟨"2.26/4",Exchange.P082.trial,Exchange.P082.verified,Exchange.P082.sensitive,Exchange.P082.intervention,Exchange.P082.ruleChange,Exchange.P082.intervention_rejected,Exchange.P082.ruleChange_rejected⟩,
   ⟨"3.1/1",Backing.P083.trial,Backing.P083.verified,Backing.P083.sensitive,Backing.P083.intervention,Backing.P083.ruleChange,Backing.P083.intervention_rejected,Backing.P083.ruleChange_rejected⟩,
   ⟨"3.1/2",Backing.P084.trial,Backing.P084.verified,Backing.P084.sensitive,Backing.P084.intervention,Backing.P084.ruleChange,Backing.P084.intervention_rejected,Backing.P084.ruleChange_rejected⟩]

noncomputable def portion8 : List Certificate :=
  [⟨"3.1/3",Backing.P085.trial,Backing.P085.verified,Backing.P085.sensitive,Backing.P085.intervention,Backing.P085.ruleChange,Backing.P085.intervention_rejected,Backing.P085.ruleChange_rejected⟩,
   ⟨"3.1/4",Backing.P086.trial,Backing.P086.verified,Backing.P086.sensitive,Backing.P086.intervention,Backing.P086.ruleChange,Backing.P086.intervention_rejected,Backing.P086.ruleChange_rejected⟩,
   ⟨"3.2/1",Penalties.P087.trial,Penalties.P087.verified,Penalties.P087.sensitive,Penalties.P087.intervention,Penalties.P087.ruleChange,Penalties.P087.intervention_rejected,Penalties.P087.ruleChange_rejected⟩,
   ⟨"3.2/2",Penalties.P088.trial,Penalties.P088.verified,Penalties.P088.sensitive,Penalties.P088.intervention,Penalties.P088.ruleChange,Penalties.P088.intervention_rejected,Penalties.P088.ruleChange_rejected⟩,
   ⟨"3.3/§",Penalties.P089.trial,Penalties.P089.verified,Penalties.P089.sensitive,Penalties.P089.intervention,Penalties.P089.ruleChange,Penalties.P089.intervention_rejected,Penalties.P089.ruleChange_rejected⟩,
   ⟨"3.4/1",Penalties.P090.trial,Penalties.P090.verified,Penalties.P090.sensitive,Penalties.P090.intervention,Penalties.P090.ruleChange,Penalties.P090.intervention_rejected,Penalties.P090.ruleChange_rejected⟩,
   ⟨"3.4/2",Penalties.P091.trial,Penalties.P091.verified,Penalties.P091.sensitive,Penalties.P091.intervention,Penalties.P091.ruleChange,Penalties.P091.intervention_rejected,Penalties.P091.ruleChange_rejected⟩,
   ⟨"3.5/1",Reduction.P092.trial,Reduction.P092.verified,Reduction.P092.sensitive,Reduction.P092.intervention,Reduction.P092.ruleChange,Reduction.P092.intervention_rejected,Reduction.P092.ruleChange_rejected⟩,
   ⟨"3.5/2",Reduction.P093.trial,Reduction.P093.verified,Reduction.P093.sensitive,Reduction.P093.intervention,Reduction.P093.ruleChange,Reduction.P093.intervention_rejected,Reduction.P093.ruleChange_rejected⟩,
   ⟨"3.5/3",Reduction.P094.trial,Reduction.P094.verified,Reduction.P094.sensitive,Reduction.P094.intervention,Reduction.P094.ruleChange,Reduction.P094.intervention_rejected,Reduction.P094.ruleChange_rejected⟩,
   ⟨"3.6/1",SuretyForm.P095.trial,SuretyForm.P095.verified,SuretyForm.P095.sensitive,SuretyForm.P095.intervention,SuretyForm.P095.ruleChange,SuretyForm.P095.intervention_rejected,SuretyForm.P095.ruleChange_rejected⟩,
   ⟨"3.6/2",SuretyForm.P096.trial,SuretyForm.P096.verified,SuretyForm.P096.sensitive,SuretyForm.P096.intervention,SuretyForm.P096.ruleChange,SuretyForm.P096.intervention_rejected,SuretyForm.P096.ruleChange_rejected⟩]

noncomputable def portion9 : List Certificate :=
  [⟨"3.6/3",SuretyForm.P097.trial,SuretyForm.P097.verified,SuretyForm.P097.sensitive,SuretyForm.P097.intervention,SuretyForm.P097.ruleChange,SuretyForm.P097.intervention_rejected,SuretyForm.P097.ruleChange_rejected⟩,
   ⟨"3.7/§",SuretyForm.P098.trial,SuretyForm.P098.verified,SuretyForm.P098.sensitive,SuretyForm.P098.intervention,SuretyForm.P098.ruleChange,SuretyForm.P098.intervention_rejected,SuretyForm.P098.ruleChange_rejected⟩,
   ⟨"3.8/1",SuretyScope.P099.trial,SuretyScope.P099.verified,SuretyScope.P099.sensitive,SuretyScope.P099.intervention,SuretyScope.P099.ruleChange,SuretyScope.P099.intervention_rejected,SuretyScope.P099.ruleChange_rejected⟩,
   ⟨"3.8/2",SuretyScope.P100.trial,SuretyScope.P100.verified,SuretyScope.P100.sensitive,SuretyScope.P100.intervention,SuretyScope.P100.ruleChange,SuretyScope.P100.intervention_rejected,SuretyScope.P100.ruleChange_rejected⟩,
   ⟨"3.8/3",SuretyScope.P101.trial,SuretyScope.P101.verified,SuretyScope.P101.sensitive,SuretyScope.P101.intervention,SuretyScope.P101.ruleChange,SuretyScope.P101.intervention_rejected,SuretyScope.P101.ruleChange_rejected⟩,
   ⟨"3.8/4",SuretyScope.P102.trial,SuretyScope.P102.verified,SuretyScope.P102.sensitive,SuretyScope.P102.intervention,SuretyScope.P102.ruleChange,SuretyScope.P102.intervention_rejected,SuretyScope.P102.ruleChange_rejected⟩,
   ⟨"3.9/1",Plea.P103.trial,Plea.P103.verified,Plea.P103.sensitive,Plea.P103.intervention,Plea.P103.ruleChange,Plea.P103.intervention_rejected,Plea.P103.ruleChange_rejected⟩,
   ⟨"3.9/2",Plea.P104.trial,Plea.P104.verified,Plea.P104.sensitive,Plea.P104.intervention,Plea.P104.ruleChange,Plea.P104.intervention_rejected,Plea.P104.ruleChange_rejected⟩,
   ⟨"3.9/3",Plea.P105.trial,Plea.P105.verified,Plea.P105.sensitive,Plea.P105.intervention,Plea.P105.ruleChange,Plea.P105.intervention_rejected,Plea.P105.ruleChange_rejected⟩,
   ⟨"3.9/4",Plea.P106.trial,Plea.P106.verified,Plea.P106.sensitive,Plea.P106.intervention,Plea.P106.ruleChange,Plea.P106.intervention_rejected,Plea.P106.ruleChange_rejected⟩,
   ⟨"3.9/5",Plea.P107.trial,Plea.P107.verified,Plea.P107.sensitive,Plea.P107.intervention,Plea.P107.ruleChange,Plea.P107.intervention_rejected,Plea.P107.ruleChange_rejected⟩,
   ⟨"3.10/1",Subrogation.P108.trial,Subrogation.P108.verified,Subrogation.P108.sensitive,Subrogation.P108.intervention,Subrogation.P108.ruleChange,Subrogation.P108.intervention_rejected,Subrogation.P108.ruleChange_rejected⟩]

noncomputable def portion10 : List Certificate :=
  [⟨"3.10/2",Subrogation.P109.trial,Subrogation.P109.verified,Subrogation.P109.sensitive,Subrogation.P109.intervention,Subrogation.P109.ruleChange,Subrogation.P109.intervention_rejected,Subrogation.P109.ruleChange_rejected⟩,
   ⟨"3.10/3",Subrogation.P110.trial,Subrogation.P110.verified,Subrogation.P110.sensitive,Subrogation.P110.intervention,Subrogation.P110.ruleChange,Subrogation.P110.intervention_rejected,Subrogation.P110.ruleChange_rejected⟩,
   ⟨"3.11/1",Warning.P111.trial,Warning.P111.verified,Warning.P111.sensitive,Warning.P111.intervention,Warning.P111.ruleChange,Warning.P111.intervention_rejected,Warning.P111.ruleChange_rejected⟩,
   ⟨"3.11/2",Warning.P112.trial,Warning.P112.verified,Warning.P112.sensitive,Warning.P112.intervention,Warning.P112.ruleChange,Warning.P112.intervention_rejected,Warning.P112.ruleChange_rejected⟩,
   ⟨"3.12/1",Discharge.P113.trial,Discharge.P113.verified,Discharge.P113.sensitive,Discharge.P113.intervention,Discharge.P113.ruleChange,Discharge.P113.intervention_rejected,Discharge.P113.ruleChange_rejected⟩,
   ⟨"3.12/2",Discharge.P114.trial,Discharge.P114.verified,Discharge.P114.sensitive,Discharge.P114.intervention,Discharge.P114.ruleChange,Discharge.P114.intervention_rejected,Discharge.P114.ruleChange_rejected⟩,
   ⟨"3.12/3",Discharge.P115.trial,Discharge.P115.verified,Discharge.P115.sensitive,Discharge.P115.intervention,Discharge.P115.ruleChange,Discharge.P115.intervention_rejected,Discharge.P115.ruleChange_rejected⟩,
   ⟨"3.12/4",Expiry.P116.trial,Expiry.P116.verified,Expiry.P116.sensitive,Expiry.P116.intervention,Expiry.P116.ruleChange,Expiry.P116.intervention_rejected,Expiry.P116.ruleChange_rejected⟩,
   ⟨"3.12/5",Expiry.P117.trial,Expiry.P117.verified,Expiry.P117.sensitive,Expiry.P117.intervention,Expiry.P117.ruleChange,Expiry.P117.intervention_rejected,Expiry.P117.ruleChange_rejected⟩,
   ⟨"3.12/6",Expiry.P118.trial,Expiry.P118.verified,Expiry.P118.sensitive,Expiry.P118.intervention,Expiry.P118.ruleChange,Expiry.P118.intervention_rejected,Expiry.P118.ruleChange_rejected⟩,
   ⟨"3.13/1",Promise.P119.trial,Promise.P119.verified,Promise.P119.sensitive,Promise.P119.intervention,Promise.P119.ruleChange,Promise.P119.intervention_rejected,Promise.P119.ruleChange_rejected⟩,
   ⟨"3.13/2",Promise.P120.trial,Promise.P120.verified,Promise.P120.sensitive,Promise.P120.intervention,Promise.P120.ruleChange,Promise.P120.intervention_rejected,Promise.P120.ruleChange_rejected⟩]

noncomputable def portion11 : List Certificate :=
  [⟨"3.13/3",Promise.P121.trial,Promise.P121.verified,Promise.P121.sensitive,Promise.P121.intervention,Promise.P121.ruleChange,Promise.P121.intervention_rejected,Promise.P121.ruleChange_rejected⟩,
   ⟨"3.13/4",Promise.P122.trial,Promise.P122.verified,Promise.P122.sensitive,Promise.P122.intervention,Promise.P122.ruleChange,Promise.P122.intervention_rejected,Promise.P122.ruleChange_rejected⟩,
   ⟨"3.13/5",Promise.P123.trial,Promise.P123.verified,Promise.P123.sensitive,Promise.P123.intervention,Promise.P123.ruleChange,Promise.P123.intervention_rejected,Promise.P123.ruleChange_rejected⟩,
   ⟨"3.14/1",Autonomy.P124.trial,Autonomy.P124.verified,Autonomy.P124.sensitive,Autonomy.P124.intervention,Autonomy.P124.ruleChange,Autonomy.P124.intervention_rejected,Autonomy.P124.ruleChange_rejected⟩,
   ⟨"3.14/2",Autonomy.P125.trial,Autonomy.P125.verified,Autonomy.P125.sensitive,Autonomy.P125.intervention,Autonomy.P125.ruleChange,Autonomy.P125.intervention_rejected,Autonomy.P125.ruleChange_rejected⟩,
   ⟨"3.14/3",Autonomy.P126.trial,Autonomy.P126.verified,Autonomy.P126.sensitive,Autonomy.P126.intervention,Autonomy.P126.ruleChange,Autonomy.P126.intervention_rejected,Autonomy.P126.ruleChange_rejected⟩,
   ⟨"3.15/1",Revisions.P127.trial,Revisions.P127.verified,Revisions.P127.sensitive,Revisions.P127.intervention,Revisions.P127.ruleChange,Revisions.P127.intervention_rejected,Revisions.P127.ruleChange_rejected⟩,
   ⟨"3.15/2",Revisions.P128.trial,Revisions.P128.verified,Revisions.P128.sensitive,Revisions.P128.intervention,Revisions.P128.ruleChange,Revisions.P128.intervention_rejected,Revisions.P128.ruleChange_rejected⟩,
   ⟨"3.15/3",Revisions.P129.trial,Revisions.P129.verified,Revisions.P129.sensitive,Revisions.P129.intervention,Revisions.P129.ruleChange,Revisions.P129.intervention_rejected,Revisions.P129.ruleChange_rejected⟩,
   ⟨"3.15/4",Revisions.P130.trial,Revisions.P130.verified,Revisions.P130.sensitive,Revisions.P130.intervention,Revisions.P130.ruleChange,Revisions.P130.intervention_rejected,Revisions.P130.ruleChange_rejected⟩,
   ⟨"3.16/1",Pairing.P131.trial,Pairing.P131.verified,Pairing.P131.sensitive,Pairing.P131.intervention,Pairing.P131.ruleChange,Pairing.P131.intervention_rejected,Pairing.P131.ruleChange_rejected⟩,
   ⟨"3.16/2",Pairing.P132.trial,Pairing.P132.verified,Pairing.P132.sensitive,Pairing.P132.intervention,Pairing.P132.ruleChange,Pairing.P132.intervention_rejected,Pairing.P132.ruleChange_rejected⟩]

noncomputable def portion12 : List Certificate :=
  [⟨"3.17/§",Present.P133.trial,Present.P133.verified,Present.P133.sensitive,Present.P133.intervention,Present.P133.ruleChange,Present.P133.intervention_rejected,Present.P133.ruleChange_rejected⟩,
   ⟨"3.18/1",Present.P134.trial,Present.P134.verified,Present.P134.sensitive,Present.P134.intervention,Present.P134.ruleChange,Present.P134.intervention_rejected,Present.P134.ruleChange_rejected⟩,
   ⟨"3.18/2",Present.P135.trial,Present.P135.verified,Present.P135.sensitive,Present.P135.intervention,Present.P135.ruleChange,Present.P135.intervention_rejected,Present.P135.ruleChange_rejected⟩,
   ⟨"3.19/1",Review.P136.trial,Review.P136.verified,Review.P136.sensitive,Review.P136.intervention,Review.P136.ruleChange,Review.P136.intervention_rejected,Review.P136.ruleChange_rejected⟩,
   ⟨"3.19/2",Review.P137.trial,Review.P137.verified,Review.P137.sensitive,Review.P137.intervention,Review.P137.ruleChange,Review.P137.intervention_rejected,Review.P137.ruleChange_rejected⟩,
   ⟨"3.19/3",Review.P138.trial,Review.P138.verified,Review.P138.sensitive,Review.P138.intervention,Review.P138.ruleChange,Review.P138.intervention_rejected,Review.P138.ruleChange_rejected⟩,
   ⟨"3.20/§",LossCurve.P139.trial,LossCurve.P139.verified,LossCurve.P139.sensitive,LossCurve.P139.intervention,LossCurve.P139.ruleChange,LossCurve.P139.intervention_rejected,LossCurve.P139.ruleChange_rejected⟩,
   ⟨"3.21/1",Suspension.P140.trial,Suspension.P140.verified,Suspension.P140.sensitive,Suspension.P140.intervention,Suspension.P140.ruleChange,Suspension.P140.intervention_rejected,Suspension.P140.ruleChange_rejected⟩,
   ⟨"3.21/2",Suspension.P141.trial,Suspension.P141.verified,Suspension.P141.sensitive,Suspension.P141.intervention,Suspension.P141.ruleChange,Suspension.P141.intervention_rejected,Suspension.P141.ruleChange_rejected⟩,
   ⟨"3.21/3",Suspension.P142.trial,Suspension.P142.verified,Suspension.P142.sensitive,Suspension.P142.intervention,Suspension.P142.ruleChange,Suspension.P142.intervention_rejected,Suspension.P142.ruleChange_rejected⟩,
   ⟨"3.21/4",Suspension.P143.trial,Suspension.P143.verified,Suspension.P143.sensitive,Suspension.P143.intervention,Suspension.P143.ruleChange,Suspension.P143.intervention_rejected,Suspension.P143.ruleChange_rejected⟩,
   ⟨"3.21/5",Suspension.P144.trial,Suspension.P144.verified,Suspension.P144.sensitive,Suspension.P144.intervention,Suspension.P144.ruleChange,Suspension.P144.intervention_rejected,Suspension.P144.ruleChange_rejected⟩]

noncomputable def portion13 : List Certificate :=
  [⟨"3.22/1",Exposure.P145.trial,Exposure.P145.verified,Exposure.P145.sensitive,Exposure.P145.intervention,Exposure.P145.ruleChange,Exposure.P145.intervention_rejected,Exposure.P145.ruleChange_rejected⟩,
   ⟨"3.22/2",Exposure.P146.trial,Exposure.P146.verified,Exposure.P146.sensitive,Exposure.P146.intervention,Exposure.P146.ruleChange,Exposure.P146.intervention_rejected,Exposure.P146.ruleChange_rejected⟩,
   ⟨"3.23/1",Ending.P147.trial,Ending.P147.verified,Ending.P147.sensitive,Ending.P147.intervention,Ending.P147.ruleChange,Ending.P147.intervention_rejected,Ending.P147.ruleChange_rejected⟩,
   ⟨"3.23/2",Ending.P148.trial,Ending.P148.verified,Ending.P148.sensitive,Ending.P148.intervention,Ending.P148.ruleChange,Ending.P148.intervention_rejected,Ending.P148.ruleChange_rejected⟩,
   ⟨"3.23/3",Ending.P149.trial,Ending.P149.verified,Ending.P149.sensitive,Ending.P149.intervention,Ending.P149.ruleChange,Ending.P149.intervention_rejected,Ending.P149.ruleChange_rejected⟩,
   ⟨"3.24/1",Exposure.P150.trial,Exposure.P150.verified,Exposure.P150.sensitive,Exposure.P150.intervention,Exposure.P150.ruleChange,Exposure.P150.intervention_rejected,Exposure.P150.ruleChange_rejected⟩,
   ⟨"3.24/2",Exposure.P151.trial,Exposure.P151.verified,Exposure.P151.sensitive,Exposure.P151.intervention,Exposure.P151.ruleChange,Exposure.P151.intervention_rejected,Exposure.P151.ruleChange_rejected⟩,
   ⟨"3.25/1",Earnest.P152.trial,Earnest.P152.verified,Earnest.P152.sensitive,Earnest.P152.intervention,Earnest.P152.ruleChange,Earnest.P152.intervention_rejected,Earnest.P152.ruleChange_rejected⟩,
   ⟨"3.25/2",Earnest.P153.trial,Earnest.P153.verified,Earnest.P153.sensitive,Earnest.P153.intervention,Earnest.P153.ruleChange,Earnest.P153.intervention_rejected,Earnest.P153.ruleChange_rejected⟩,
   ⟨"3.25/3",Earnest.P154.trial,Earnest.P154.verified,Earnest.P154.sensitive,Earnest.P154.intervention,Earnest.P154.ruleChange,Earnest.P154.intervention_rejected,Earnest.P154.ruleChange_rejected⟩,
   ⟨"3.25/4",Earnest.P155.trial,Earnest.P155.verified,Earnest.P155.sensitive,Earnest.P155.intervention,Earnest.P155.ruleChange,Earnest.P155.intervention_rejected,Earnest.P155.ruleChange_rejected⟩,
   ⟨"3.26/1",Double.P156.trial,Double.P156.verified,Double.P156.sensitive,Double.P156.intervention,Double.P156.ruleChange,Double.P156.intervention_rejected,Double.P156.ruleChange_rejected⟩]

noncomputable def portion14 : List Certificate :=
  [⟨"3.26/2",Double.P157.trial,Double.P157.verified,Double.P157.sensitive,Double.P157.intervention,Double.P157.ruleChange,Double.P157.intervention_rejected,Double.P157.ruleChange_rejected⟩,
   ⟨"3.27/1",Reserve.P158.trial,Reserve.P158.verified,Reserve.P158.sensitive,Reserve.P158.intervention,Reserve.P158.ruleChange,Reserve.P158.intervention_rejected,Reserve.P158.ruleChange_rejected⟩,
   ⟨"3.27/2",Reserve.P159.trial,Reserve.P159.verified,Reserve.P159.sensitive,Reserve.P159.intervention,Reserve.P159.ruleChange,Reserve.P159.intervention_rejected,Reserve.P159.ruleChange_rejected⟩,
   ⟨"3.27/3",Reserve.P160.trial,Reserve.P160.verified,Reserve.P160.sensitive,Reserve.P160.intervention,Reserve.P160.ruleChange,Reserve.P160.intervention_rejected,Reserve.P160.ruleChange_rejected⟩,
   ⟨"3.27/4",Reserve.P161.trial,Reserve.P161.verified,Reserve.P161.sensitive,Reserve.P161.intervention,Reserve.P161.ruleChange,Reserve.P161.intervention_rejected,Reserve.P161.ruleChange_rejected⟩,
   ⟨"3.28/§",Reserve.P162.trial,Reserve.P162.verified,Reserve.P162.sensitive,Reserve.P162.intervention,Reserve.P162.ruleChange,Reserve.P162.intervention_rejected,Reserve.P162.ruleChange_rejected⟩,
   ⟨"4.1/1",Title.P163.trial,Title.P163.verified,Title.P163.sensitive,Title.P163.intervention,Title.P163.ruleChange,Title.P163.intervention_rejected,Title.P163.ruleChange_rejected⟩,
   ⟨"4.1/2",Title.P164.trial,Title.P164.verified,Title.P164.sensitive,Title.P164.intervention,Title.P164.ruleChange,Title.P164.intervention_rejected,Title.P164.ruleChange_rejected⟩,
   ⟨"4.1/3",Title.P165.trial,Title.P165.verified,Title.P165.sensitive,Title.P165.intervention,Title.P165.ruleChange,Title.P165.intervention_rejected,Title.P165.ruleChange_rejected⟩,
   ⟨"4.1/4",Title.P166.trial,Title.P166.verified,Title.P166.sensitive,Title.P166.intervention,Title.P166.ruleChange,Title.P166.intervention_rejected,Title.P166.ruleChange_rejected⟩,
   ⟨"4.2/§",Portion.P167.trial,Portion.P167.verified,Portion.P167.sensitive,Portion.P167.intervention,Portion.P167.ruleChange,Portion.P167.intervention_rejected,Portion.P167.ruleChange_rejected⟩,
   ⟨"4.3/1",Portion.P168.trial,Portion.P168.verified,Portion.P168.sensitive,Portion.P168.intervention,Portion.P168.ruleChange,Portion.P168.intervention_rejected,Portion.P168.ruleChange_rejected⟩]

noncomputable def portion15 : List Certificate :=
  [⟨"4.3/2",Portion.P169.trial,Portion.P169.verified,Portion.P169.sensitive,Portion.P169.intervention,Portion.P169.ruleChange,Portion.P169.intervention_rejected,Portion.P169.ruleChange_rejected⟩,
   ⟨"4.3/3",Portion.P170.trial,Portion.P170.verified,Portion.P170.sensitive,Portion.P170.intervention,Portion.P170.ruleChange,Portion.P170.intervention_rejected,Portion.P170.ruleChange_rejected⟩,
   ⟨"4.4/1",Transfer.P171.trial,Transfer.P171.verified,Transfer.P171.sensitive,Transfer.P171.intervention,Transfer.P171.ruleChange,Transfer.P171.intervention_rejected,Transfer.P171.ruleChange_rejected⟩,
   ⟨"4.4/2",Letters.P172.trial,Letters.P172.verified,Letters.P172.sensitive,Letters.P172.intervention,Letters.P172.ruleChange,Letters.P172.intervention_rejected,Letters.P172.ruleChange_rejected⟩,
   ⟨"4.4/3",Letters.P173.trial,Letters.P173.verified,Letters.P173.sensitive,Letters.P173.intervention,Letters.P173.ruleChange,Letters.P173.intervention_rejected,Letters.P173.ruleChange_rejected⟩,
   ⟨"4.5/§",Letters.P174.trial,Letters.P174.verified,Letters.P174.sensitive,Letters.P174.intervention,Letters.P174.ruleChange,Letters.P174.intervention_rejected,Letters.P174.ruleChange_rejected⟩,
   ⟨"4.6/1",Insurance.P175.trial,Insurance.P175.verified,Insurance.P175.sensitive,Insurance.P175.intervention,Insurance.P175.ruleChange,Insurance.P175.intervention_rejected,Insurance.P175.ruleChange_rejected⟩,
   ⟨"4.6/2",Insurance.P176.trial,Insurance.P176.verified,Insurance.P176.sensitive,Insurance.P176.intervention,Insurance.P176.ruleChange,Insurance.P176.intervention_rejected,Insurance.P176.ruleChange_rejected⟩,
   ⟨"4.7/1",Transfer.P177.trial,Transfer.P177.verified,Transfer.P177.sensitive,Transfer.P177.intervention,Transfer.P177.ruleChange,Transfer.P177.intervention_rejected,Transfer.P177.ruleChange_rejected⟩,
   ⟨"4.7/2",Assents.P178.trial,Assents.P178.verified,Assents.P178.sensitive,Assents.P178.intervention,Assents.P178.ruleChange,Assents.P178.intervention_rejected,Assents.P178.ruleChange_rejected⟩,
   ⟨"4.7/3",Assents.P179.trial,Assents.P179.verified,Assents.P179.sensitive,Assents.P179.intervention,Assents.P179.ruleChange,Assents.P179.intervention_rejected,Assents.P179.ruleChange_rejected⟩,
   ⟨"4.7/4",Assents.P180.trial,Assents.P180.verified,Assents.P180.sensitive,Assents.P180.intervention,Assents.P180.ruleChange,Assents.P180.intervention_rejected,Assents.P180.ruleChange_rejected⟩]

noncomputable def portion16 : List Certificate :=
  [⟨"4.7/5",Assents.P181.trial,Assents.P181.verified,Assents.P181.sensitive,Assents.P181.intervention,Assents.P181.ruleChange,Assents.P181.intervention_rejected,Assents.P181.ruleChange_rejected⟩,
   ⟨"4.8/1",Future.P182.trial,Future.P182.verified,Future.P182.sensitive,Future.P182.intervention,Future.P182.ruleChange,Future.P182.intervention_rejected,Future.P182.ruleChange_rejected⟩,
   ⟨"4.8/2",Future.P183.trial,Future.P183.verified,Future.P183.sensitive,Future.P183.intervention,Future.P183.ruleChange,Future.P183.intervention_rejected,Future.P183.ruleChange_rejected⟩,
   ⟨"4.9/1",Formal.P184.trial,Formal.P184.verified,Formal.P184.sensitive,Formal.P184.intervention,Formal.P184.ruleChange,Formal.P184.intervention_rejected,Formal.P184.ruleChange_rejected⟩,
   ⟨"4.9/2",Formal.P185.trial,Formal.P185.verified,Formal.P185.sensitive,Formal.P185.intervention,Formal.P185.ruleChange,Formal.P185.intervention_rejected,Formal.P185.ruleChange_rejected⟩,
   ⟨"4.10/1",Trading.P186.trial,Trading.P186.verified,Trading.P186.sensitive,Trading.P186.intervention,Trading.P186.ruleChange,Trading.P186.intervention_rejected,Trading.P186.ruleChange_rejected⟩,
   ⟨"4.10/2",Trading.P187.trial,Trading.P187.verified,Trading.P187.sensitive,Trading.P187.intervention,Trading.P187.ruleChange,Trading.P187.intervention_rejected,Trading.P187.ruleChange_rejected⟩,
   ⟨"4.10/3",Trading.P188.trial,Trading.P188.verified,Trading.P188.sensitive,Trading.P188.intervention,Trading.P188.ruleChange,Trading.P188.intervention_rejected,Trading.P188.ruleChange_rejected⟩,
   ⟨"4.11/1",Seller.P189.trial,Seller.P189.verified,Seller.P189.sensitive,Seller.P189.intervention,Seller.P189.ruleChange,Seller.P189.intervention_rejected,Seller.P189.ruleChange_rejected⟩,
   ⟨"4.11/2",Seller.P190.trial,Seller.P190.verified,Seller.P190.sensitive,Seller.P190.intervention,Seller.P190.ruleChange,Seller.P190.intervention_rejected,Seller.P190.ruleChange_rejected⟩,
   ⟨"4.11/3",Seller.P191.trial,Seller.P191.verified,Seller.P191.sensitive,Seller.P191.intervention,Seller.P191.ruleChange,Seller.P191.intervention_rejected,Seller.P191.ruleChange_rejected⟩,
   ⟨"4.11/4",Seller.P192.trial,Seller.P192.verified,Seller.P192.sensitive,Seller.P192.intervention,Seller.P192.ruleChange,Seller.P192.intervention_rejected,Seller.P192.ruleChange_rejected⟩]

noncomputable def portion17 : List Certificate :=
  [⟨"4.12/1",Takeover.P193.trial,Takeover.P193.verified,Takeover.P193.sensitive,Takeover.P193.intervention,Takeover.P193.ruleChange,Takeover.P193.intervention_rejected,Takeover.P193.ruleChange_rejected⟩,
   ⟨"4.12/2",Takeover.P194.trial,Takeover.P194.verified,Takeover.P194.sensitive,Takeover.P194.intervention,Takeover.P194.ruleChange,Takeover.P194.intervention_rejected,Takeover.P194.ruleChange_rejected⟩,
   ⟨"4.12/3",Takeover.P195.trial,Takeover.P195.verified,Takeover.P195.sensitive,Takeover.P195.intervention,Takeover.P195.ruleChange,Takeover.P195.intervention_rejected,Takeover.P195.ruleChange_rejected⟩,
   ⟨"4.12/4",Takeover.P196.trial,Takeover.P196.verified,Takeover.P196.sensitive,Takeover.P196.intervention,Takeover.P196.ruleChange,Takeover.P196.intervention_rejected,Takeover.P196.ruleChange_rejected⟩,
   ⟨"4.13/§",Takeover.P197.trial,Takeover.P197.verified,Takeover.P197.sensitive,Takeover.P197.intervention,Takeover.P197.ruleChange,Takeover.P197.intervention_rejected,Takeover.P197.ruleChange_rejected⟩,
   ⟨"4.14/1",PledgeMove.P198.trial,PledgeMove.P198.verified,PledgeMove.P198.sensitive,PledgeMove.P198.intervention,PledgeMove.P198.ruleChange,PledgeMove.P198.intervention_rejected,PledgeMove.P198.ruleChange_rejected⟩,
   ⟨"4.14/2",PledgeMove.P199.trial,PledgeMove.P199.verified,PledgeMove.P199.sensitive,PledgeMove.P199.intervention,PledgeMove.P199.ruleChange,PledgeMove.P199.intervention_rejected,PledgeMove.P199.ruleChange_rejected⟩,
   ⟨"4.14/3",PledgeMove.P200.trial,PledgeMove.P200.verified,PledgeMove.P200.sensitive,PledgeMove.P200.intervention,PledgeMove.P200.ruleChange,PledgeMove.P200.intervention_rejected,PledgeMove.P200.ruleChange_rejected⟩,
   ⟨"4.15/1",Succession.P201.trial,Succession.P201.verified,Succession.P201.sensitive,Succession.P201.intervention,Succession.P201.ruleChange,Succession.P201.intervention_rejected,Succession.P201.ruleChange_rejected⟩,
   ⟨"4.15/2",Succession.P202.trial,Succession.P202.verified,Succession.P202.sensitive,Succession.P202.intervention,Succession.P202.ruleChange,Succession.P202.intervention_rejected,Succession.P202.ruleChange_rejected⟩,
   ⟨"4.16/§",Succession.P203.trial,Succession.P203.verified,Succession.P203.sensitive,Succession.P203.intervention,Succession.P203.ruleChange,Succession.P203.intervention_rejected,Succession.P203.ruleChange_rejected⟩,
   ⟨"5.1/1",WorkLoss.P204.trial,WorkLoss.P204.verified,WorkLoss.P204.sensitive,WorkLoss.P204.intervention,WorkLoss.P204.ruleChange,WorkLoss.P204.intervention_rejected,WorkLoss.P204.ruleChange_rejected⟩]

noncomputable def portion18 : List Certificate :=
  [⟨"5.1/2",WorkLoss.P205.trial,WorkLoss.P205.verified,WorkLoss.P205.sensitive,WorkLoss.P205.intervention,WorkLoss.P205.ruleChange,WorkLoss.P205.intervention_rejected,WorkLoss.P205.ruleChange_rejected⟩,
   ⟨"5.1/3",WorkLoss.P206.trial,WorkLoss.P206.verified,WorkLoss.P206.sensitive,WorkLoss.P206.intervention,WorkLoss.P206.ruleChange,WorkLoss.P206.intervention_rejected,WorkLoss.P206.ruleChange_rejected⟩,
   ⟨"5.1/4",Opportunity.P207.trial,Opportunity.P207.verified,Opportunity.P207.sensitive,Opportunity.P207.intervention,Opportunity.P207.ruleChange,Opportunity.P207.intervention_rejected,Opportunity.P207.ruleChange_rejected⟩,
   ⟨"5.1/5",Opportunity.P208.trial,Opportunity.P208.verified,Opportunity.P208.sensitive,Opportunity.P208.intervention,Opportunity.P208.ruleChange,Opportunity.P208.intervention_rejected,Opportunity.P208.ruleChange_rejected⟩,
   ⟨"5.1/6",Opportunity.P209.trial,Opportunity.P209.verified,Opportunity.P209.sensitive,Opportunity.P209.intervention,Opportunity.P209.ruleChange,Opportunity.P209.intervention_rejected,Opportunity.P209.ruleChange_rejected⟩,
   ⟨"5.2/1",Replace.P210.trial,Replace.P210.verified,Replace.P210.sensitive,Replace.P210.intervention,Replace.P210.ruleChange,Replace.P210.intervention_rejected,Replace.P210.ruleChange_rejected⟩,
   ⟨"5.2/2",Replace.P211.trial,Replace.P211.verified,Replace.P211.sensitive,Replace.P211.intervention,Replace.P211.ruleChange,Replace.P211.intervention_rejected,Replace.P211.ruleChange_rejected⟩,
   ⟨"5.2/3",Replace.P212.trial,Replace.P212.verified,Replace.P212.sensitive,Replace.P212.intervention,Replace.P212.ruleChange,Replace.P212.intervention_rejected,Replace.P212.ruleChange_rejected⟩,
   ⟨"5.3/1",Recover.P213.trial,Recover.P213.verified,Recover.P213.sensitive,Recover.P213.intervention,Recover.P213.ruleChange,Recover.P213.intervention_rejected,Recover.P213.ruleChange_rejected⟩,
   ⟨"5.3/2",Recover.P214.trial,Recover.P214.verified,Recover.P214.sensitive,Recover.P214.intervention,Recover.P214.ruleChange,Recover.P214.intervention_rejected,Recover.P214.ruleChange_rejected⟩,
   ⟨"5.4/1",Interest.P215.trial,Interest.P215.verified,Interest.P215.sensitive,Interest.P215.intervention,Interest.P215.ruleChange,Interest.P215.intervention_rejected,Interest.P215.ruleChange_rejected⟩,
   ⟨"5.4/2",Interest.P216.trial,Interest.P216.verified,Interest.P216.sensitive,Interest.P216.intervention,Interest.P216.ruleChange,Interest.P216.intervention_rejected,Interest.P216.ruleChange_rejected⟩]

noncomputable def portion19 : List Certificate :=
  [⟨"5.4/3",Interest.P217.trial,Interest.P217.verified,Interest.P217.sensitive,Interest.P217.intervention,Interest.P217.ruleChange,Interest.P217.intervention_rejected,Interest.P217.ruleChange_rejected⟩,
   ⟨"5.4/4",Charge.P218.trial,Charge.P218.verified,Charge.P218.sensitive,Charge.P218.intervention,Charge.P218.ruleChange,Charge.P218.intervention_rejected,Charge.P218.ruleChange_rejected⟩,
   ⟨"5.4/5",Charge.P219.trial,Charge.P219.verified,Charge.P219.sensitive,Charge.P219.intervention,Charge.P219.ruleChange,Charge.P219.intervention_rejected,Charge.P219.ruleChange_rejected⟩,
   ⟨"5.4/6",Charge.P220.trial,Charge.P220.verified,Charge.P220.sensitive,Charge.P220.intervention,Charge.P220.ruleChange,Charge.P220.intervention_rejected,Charge.P220.ruleChange_rejected⟩,
   ⟨"5.5/1",Machine.P221.trial,Machine.P221.verified,Machine.P221.sensitive,Machine.P221.intervention,Machine.P221.ruleChange,Machine.P221.intervention_rejected,Machine.P221.ruleChange_rejected⟩,
   ⟨"5.5/2",Machine.P222.trial,Machine.P222.verified,Machine.P222.sensitive,Machine.P222.intervention,Machine.P222.ruleChange,Machine.P222.intervention_rejected,Machine.P222.ruleChange_rejected⟩,
   ⟨"5.5/3",Machine.P223.trial,Machine.P223.verified,Machine.P223.sensitive,Machine.P223.intervention,Machine.P223.ruleChange,Machine.P223.intervention_rejected,Machine.P223.ruleChange_rejected⟩,
   ⟨"5.6/§",Remission.P224.trial,Remission.P224.verified,Remission.P224.sensitive,Remission.P224.intervention,Remission.P224.ruleChange,Remission.P224.intervention_rejected,Remission.P224.ruleChange_rejected⟩,
   ⟨"5.7/§",Remission.P225.trial,Remission.P225.verified,Remission.P225.sensitive,Remission.P225.intervention,Remission.P225.ruleChange,Remission.P225.intervention_rejected,Remission.P225.ruleChange_rejected⟩,
   ⟨"5.8/1",Additional.P226.trial,Additional.P226.verified,Additional.P226.sensitive,Additional.P226.intervention,Additional.P226.ruleChange,Additional.P226.intervention_rejected,Additional.P226.ruleChange_rejected⟩,
   ⟨"5.8/2",Additional.P227.trial,Additional.P227.verified,Additional.P227.sensitive,Additional.P227.intervention,Additional.P227.ruleChange,Additional.P227.intervention_rejected,Additional.P227.ruleChange_rejected⟩,
   ⟨"5.8/3",Additional.P228.trial,Additional.P228.verified,Additional.P228.sensitive,Additional.P228.intervention,Additional.P228.ruleChange,Additional.P228.intervention_rejected,Additional.P228.ruleChange_rejected⟩]

noncomputable def portion20 : List Certificate :=
  [⟨"5.8/4",Additional.P229.trial,Additional.P229.verified,Additional.P229.sensitive,Additional.P229.intervention,Additional.P229.ruleChange,Additional.P229.intervention_rejected,Additional.P229.ruleChange_rejected⟩,
   ⟨"5.9/1",Ceilings.P230.trial,Ceilings.P230.verified,Ceilings.P230.sensitive,Ceilings.P230.intervention,Ceilings.P230.ruleChange,Ceilings.P230.intervention_rejected,Ceilings.P230.ruleChange_rejected⟩,
   ⟨"5.9/2",Ceilings.P231.trial,Ceilings.P231.verified,Ceilings.P231.sensitive,Ceilings.P231.intervention,Ceilings.P231.ruleChange,Ceilings.P231.intervention_rejected,Ceilings.P231.ruleChange_rejected⟩,
   ⟨"5.10/1",Fault.P232.trial,Fault.P232.verified,Fault.P232.sensitive,Fault.P232.intervention,Fault.P232.ruleChange,Fault.P232.intervention_rejected,Fault.P232.ruleChange_rejected⟩,
   ⟨"5.10/2",Fault.P233.trial,Fault.P233.verified,Fault.P233.sensitive,Fault.P233.intervention,Fault.P233.ruleChange,Fault.P233.intervention_rejected,Fault.P233.ruleChange_rejected⟩,
   ⟨"5.10/3",Fault.P234.trial,Fault.P234.verified,Fault.P234.sensitive,Fault.P234.intervention,Fault.P234.ruleChange,Fault.P234.intervention_rejected,Fault.P234.ruleChange_rejected⟩,
   ⟨"5.10/4",Fault.P235.trial,Fault.P235.verified,Fault.P235.sensitive,Fault.P235.intervention,Fault.P235.ruleChange,Fault.P235.intervention_rejected,Fault.P235.ruleChange_rejected⟩,
   ⟨"5.11/§",Actors.P236.trial,Actors.P236.verified,Actors.P236.sensitive,Actors.P236.intervention,Actors.P236.ruleChange,Actors.P236.intervention_rejected,Actors.P236.ruleChange_rejected⟩,
   ⟨"5.12/§",Actors.P237.trial,Actors.P237.verified,Actors.P237.sensitive,Actors.P237.intervention,Actors.P237.ruleChange,Actors.P237.intervention_rejected,Actors.P237.ruleChange_rejected⟩,
   ⟨"5.13/1",SharedFault.P238.trial,SharedFault.P238.verified,SharedFault.P238.sensitive,SharedFault.P238.intervention,SharedFault.P238.ruleChange,SharedFault.P238.intervention_rejected,SharedFault.P238.ruleChange_rejected⟩,
   ⟨"5.13/2",SharedFault.P239.trial,SharedFault.P239.verified,SharedFault.P239.sensitive,SharedFault.P239.intervention,SharedFault.P239.ruleChange,SharedFault.P239.intervention_rejected,SharedFault.P239.ruleChange_rejected⟩,
   ⟨"5.14/1",Hindrance.P240.trial,Hindrance.P240.verified,Hindrance.P240.sensitive,Hindrance.P240.intervention,Hindrance.P240.ruleChange,Hindrance.P240.intervention_rejected,Hindrance.P240.ruleChange_rejected⟩]

noncomputable def portion21 : List Certificate :=
  [⟨"5.14/2",Hindrance.P241.trial,Hindrance.P241.verified,Hindrance.P241.sensitive,Hindrance.P241.intervention,Hindrance.P241.ruleChange,Hindrance.P241.intervention_rejected,Hindrance.P241.ruleChange_rejected⟩,
   ⟨"5.14/3",Hindrance.P242.trial,Hindrance.P242.verified,Hindrance.P242.sensitive,Hindrance.P242.intervention,Hindrance.P242.ruleChange,Hindrance.P242.intervention_rejected,Hindrance.P242.ruleChange_rejected⟩,
   ⟨"5.15/1",Hindrance.P243.trial,Hindrance.P243.verified,Hindrance.P243.sensitive,Hindrance.P243.intervention,Hindrance.P243.ruleChange,Hindrance.P243.intervention_rejected,Hindrance.P243.ruleChange_rejected⟩,
   ⟨"5.15/2",Hindrance.P244.trial,Hindrance.P244.verified,Hindrance.P244.sensitive,Hindrance.P244.intervention,Hindrance.P244.ruleChange,Hindrance.P244.intervention_rejected,Hindrance.P244.ruleChange_rejected⟩,
   ⟨"5.15/3",Hindrance.P245.trial,Hindrance.P245.verified,Hindrance.P245.sensitive,Hindrance.P245.intervention,Hindrance.P245.ruleChange,Hindrance.P245.intervention_rejected,Hindrance.P245.ruleChange_rejected⟩,
   ⟨"5.16/1",IndemnityCases.P246.trial,IndemnityCases.P246.verified,IndemnityCases.P246.sensitive,IndemnityCases.P246.intervention,IndemnityCases.P246.ruleChange,IndemnityCases.P246.intervention_rejected,IndemnityCases.P246.ruleChange_rejected⟩,
   ⟨"5.16/2",IndemnityCases.P247.trial,IndemnityCases.P247.verified,IndemnityCases.P247.sensitive,IndemnityCases.P247.intervention,IndemnityCases.P247.ruleChange,IndemnityCases.P247.intervention_rejected,IndemnityCases.P247.ruleChange_rejected⟩,
   ⟨"5.16/3",IndemnityCases.P248.trial,IndemnityCases.P248.verified,IndemnityCases.P248.sensitive,IndemnityCases.P248.intervention,IndemnityCases.P248.ruleChange,IndemnityCases.P248.intervention_rejected,IndemnityCases.P248.ruleChange_rejected⟩,
   ⟨"5.16/4",IndemnityCases.P249.trial,IndemnityCases.P249.verified,IndemnityCases.P249.sensitive,IndemnityCases.P249.intervention,IndemnityCases.P249.ruleChange,IndemnityCases.P249.intervention_rejected,IndemnityCases.P249.ruleChange_rejected⟩,
   ⟨"5.16/5",IndemnityCases.P250.trial,IndemnityCases.P250.verified,IndemnityCases.P250.sensitive,IndemnityCases.P250.intervention,IndemnityCases.P250.ruleChange,IndemnityCases.P250.intervention_rejected,IndemnityCases.P250.ruleChange_rejected⟩,
   ⟨"6.1/1",EndBook.P251.trial,EndBook.P251.verified,EndBook.P251.sensitive,EndBook.P251.intervention,EndBook.P251.ruleChange,EndBook.P251.intervention_rejected,EndBook.P251.ruleChange_rejected⟩,
   ⟨"6.1/2",EndBook.P252.trial,EndBook.P252.verified,EndBook.P252.sensitive,EndBook.P252.intervention,EndBook.P252.ruleChange,EndBook.P252.intervention_rejected,EndBook.P252.ruleChange_rejected⟩]

noncomputable def portion22 : List Certificate :=
  [⟨"6.1/3",EndBook.P253.trial,EndBook.P253.verified,EndBook.P253.sensitive,EndBook.P253.intervention,EndBook.P253.ruleChange,EndBook.P253.intervention_rejected,EndBook.P253.ruleChange_rejected⟩,
   ⟨"6.2/1",ProofOfPayment.P254.trial,ProofOfPayment.P254.verified,ProofOfPayment.P254.sensitive,ProofOfPayment.P254.intervention,ProofOfPayment.P254.ruleChange,ProofOfPayment.P254.intervention_rejected,ProofOfPayment.P254.ruleChange_rejected⟩,
   ⟨"6.2/2",ProofOfPayment.P255.trial,ProofOfPayment.P255.verified,ProofOfPayment.P255.sensitive,ProofOfPayment.P255.intervention,ProofOfPayment.P255.ruleChange,ProofOfPayment.P255.intervention_rejected,ProofOfPayment.P255.ruleChange_rejected⟩,
   ⟨"6.3/§",ProofOfPayment.P256.trial,ProofOfPayment.P256.verified,ProofOfPayment.P256.sensitive,ProofOfPayment.P256.intervention,ProofOfPayment.P256.ruleChange,ProofOfPayment.P256.intervention_rejected,ProofOfPayment.P256.ruleChange_rejected⟩,
   ⟨"6.4/§",Transfer.P257.trial,Transfer.P257.verified,Transfer.P257.sensitive,Transfer.P257.intervention,Transfer.P257.ruleChange,Transfer.P257.intervention_rejected,Transfer.P257.ruleChange_rejected⟩,
   ⟨"6.5/§",Veto.P258.trial,Veto.P258.verified,Veto.P258.sensitive,Veto.P258.intervention,Veto.P258.ruleChange,Veto.P258.intervention_rejected,Veto.P258.ruleChange_rejected⟩,
   ⟨"6.6/§",Transfer.P259.trial,Transfer.P259.verified,Transfer.P259.sensitive,Transfer.P259.intervention,Transfer.P259.ruleChange,Transfer.P259.intervention_rejected,Transfer.P259.ruleChange_rejected⟩,
   ⟨"6.7/§",Veto.P260.trial,Veto.P260.verified,Veto.P260.sensitive,Veto.P260.intervention,Veto.P260.ruleChange,Veto.P260.intervention_rejected,Veto.P260.ruleChange_rejected⟩,
   ⟨"6.8/1",RepairDebt.P261.trial,RepairDebt.P261.verified,RepairDebt.P261.sensitive,RepairDebt.P261.intervention,RepairDebt.P261.ruleChange,RepairDebt.P261.intervention_rejected,RepairDebt.P261.ruleChange_rejected⟩,
   ⟨"6.8/2",RepairDebt.P262.trial,RepairDebt.P262.verified,RepairDebt.P262.sensitive,RepairDebt.P262.intervention,RepairDebt.P262.ruleChange,RepairDebt.P262.intervention_rejected,RepairDebt.P262.ruleChange_rejected⟩,
   ⟨"6.9/1",Waiver.P263.trial,Waiver.P263.verified,Waiver.P263.sensitive,Waiver.P263.intervention,Waiver.P263.ruleChange,Waiver.P263.intervention_rejected,Waiver.P263.ruleChange_rejected⟩,
   ⟨"6.9/2",Waiver.P264.trial,Waiver.P264.verified,Waiver.P264.sensitive,Waiver.P264.intervention,Waiver.P264.ruleChange,Waiver.P264.intervention_rejected,Waiver.P264.ruleChange_rejected⟩]

noncomputable def portion23 : List Certificate :=
  [⟨"6.10/1",CanvasLoss.P265.trial,CanvasLoss.P265.verified,CanvasLoss.P265.sensitive,CanvasLoss.P265.intervention,CanvasLoss.P265.ruleChange,CanvasLoss.P265.intervention_rejected,CanvasLoss.P265.ruleChange_rejected⟩,
   ⟨"6.10/2",CanvasLoss.P266.trial,CanvasLoss.P266.verified,CanvasLoss.P266.sensitive,CanvasLoss.P266.intervention,CanvasLoss.P266.ruleChange,CanvasLoss.P266.intervention_rejected,CanvasLoss.P266.ruleChange_rejected⟩,
   ⟨"6.11/1",ExportBan.P267.trial,ExportBan.P267.verified,ExportBan.P267.sensitive,ExportBan.P267.intervention,ExportBan.P267.ruleChange,ExportBan.P267.intervention_rejected,ExportBan.P267.ruleChange_rejected⟩,
   ⟨"6.11/2",ExportBan.P268.trial,ExportBan.P268.verified,ExportBan.P268.sensitive,ExportBan.P268.intervention,ExportBan.P268.ruleChange,ExportBan.P268.intervention_rejected,ExportBan.P268.ruleChange_rejected⟩,
   ⟨"6.11/3",ExportBan.P269.trial,ExportBan.P269.verified,ExportBan.P269.sensitive,ExportBan.P269.intervention,ExportBan.P269.ruleChange,ExportBan.P269.intervention_rejected,ExportBan.P269.ruleChange_rejected⟩,
   ⟨"6.12/1",RemainingPart.P270.trial,RemainingPart.P270.verified,RemainingPart.P270.sensitive,RemainingPart.P270.intervention,RemainingPart.P270.ruleChange,RemainingPart.P270.intervention_rejected,RemainingPart.P270.ruleChange_rejected⟩,
   ⟨"6.12/2",RemainingPart.P271.trial,RemainingPart.P271.verified,RemainingPart.P271.sensitive,RemainingPart.P271.intervention,RemainingPart.P271.ruleChange,RemainingPart.P271.intervention_rejected,RemainingPart.P271.ruleChange_rejected⟩,
   ⟨"6.13/§",RemainingPart.P272.trial,RemainingPart.P272.verified,RemainingPart.P272.sensitive,RemainingPart.P272.intervention,RemainingPart.P272.ruleChange,RemainingPart.P272.intervention_rejected,RemainingPart.P272.ruleChange_rejected⟩]

noncomputable def certificates : List Certificate :=
  [portion1, portion2, portion3, portion4, portion5, portion6, portion7, portion8, portion9, portion10, portion11, portion12, portion13, portion14, portion15, portion16, portion17, portion18, portion19, portion20, portion21, portion22, portion23].join

theorem positions : certificates.map Certificate.position =
  ["1.1/1","1.1/2","1.1/3","1.2/1","1.2/2","1.2/3","1.3/1","1.3/2","1.3/3","1.4/1","1.4/2","1.5/§",
   "1.6/1","1.6/2","2.1/§","2.2/1","2.2/2","2.2/3","2.3/§","2.4/1","2.4/2","2.4/3","2.5/§","2.6/1",
   "2.6/2","2.7/1","2.7/2","2.7/3","2.7/4","2.7/5","2.7/6","2.8/1","2.8/2","2.9/§","2.10/1","2.10/1/1",
   "2.10/1/2","2.10/1/3","2.10/1/4","2.10/1/5","2.10/1/6","2.10/2","2.11/1","2.11/2","2.11/3","2.12/1","2.12/2","2.13/§",
   "2.14/§","2.15/1","2.15/2","2.15/3","2.16/1","2.16/2","2.17/1","2.17/2","2.18/§","2.19/1","2.19/2","2.20/1",
   "2.20/2","2.21/§","2.22/1","2.22/2","2.22/3","2.23/1","2.23/2","2.23/3","2.23/4","2.24/1","2.24/1/1","2.24/1/2",
   "2.24/1/3","2.24/1/4","2.24/1.1","2.24/2","2.24/3","2.25/§","2.26/1","2.26/2","2.26/3","2.26/4","3.1/1","3.1/2",
   "3.1/3","3.1/4","3.2/1","3.2/2","3.3/§","3.4/1","3.4/2","3.5/1","3.5/2","3.5/3","3.6/1","3.6/2",
   "3.6/3","3.7/§","3.8/1","3.8/2","3.8/3","3.8/4","3.9/1","3.9/2","3.9/3","3.9/4","3.9/5","3.10/1",
   "3.10/2","3.10/3","3.11/1","3.11/2","3.12/1","3.12/2","3.12/3","3.12/4","3.12/5","3.12/6","3.13/1","3.13/2",
   "3.13/3","3.13/4","3.13/5","3.14/1","3.14/2","3.14/3","3.15/1","3.15/2","3.15/3","3.15/4","3.16/1","3.16/2",
   "3.17/§","3.18/1","3.18/2","3.19/1","3.19/2","3.19/3","3.20/§","3.21/1","3.21/2","3.21/3","3.21/4","3.21/5",
   "3.22/1","3.22/2","3.23/1","3.23/2","3.23/3","3.24/1","3.24/2","3.25/1","3.25/2","3.25/3","3.25/4","3.26/1",
   "3.26/2","3.27/1","3.27/2","3.27/3","3.27/4","3.28/§","4.1/1","4.1/2","4.1/3","4.1/4","4.2/§","4.3/1",
   "4.3/2","4.3/3","4.4/1","4.4/2","4.4/3","4.5/§","4.6/1","4.6/2","4.7/1","4.7/2","4.7/3","4.7/4",
   "4.7/5","4.8/1","4.8/2","4.9/1","4.9/2","4.10/1","4.10/2","4.10/3","4.11/1","4.11/2","4.11/3","4.11/4",
   "4.12/1","4.12/2","4.12/3","4.12/4","4.13/§","4.14/1","4.14/2","4.14/3","4.15/1","4.15/2","4.16/§","5.1/1",
   "5.1/2","5.1/3","5.1/4","5.1/5","5.1/6","5.2/1","5.2/2","5.2/3","5.3/1","5.3/2","5.4/1","5.4/2",
   "5.4/3","5.4/4","5.4/5","5.4/6","5.5/1","5.5/2","5.5/3","5.6/§","5.7/§","5.8/1","5.8/2","5.8/3",
   "5.8/4","5.9/1","5.9/2","5.10/1","5.10/2","5.10/3","5.10/4","5.11/§","5.12/§","5.13/1","5.13/2","5.14/1",
   "5.14/2","5.14/3","5.15/1","5.15/2","5.15/3","5.16/1","5.16/2","5.16/3","5.16/4","5.16/5","6.1/1","6.1/2",
   "6.1/3","6.2/1","6.2/2","6.3/§","6.4/§","6.5/§","6.6/§","6.7/§","6.8/1","6.8/2","6.9/1","6.9/2",
   "6.10/1","6.10/2","6.11/1","6.11/2","6.11/3","6.12/1","6.12/2","6.13/§"] := by rfl

theorem count : certificates.length = 272 := by rfl

def Distinct {α : Type} : List α → Prop
  | [] => True
  | s :: tail => s ∉ tail ∧ Distinct tail

def uniqueCodes : List Nat → Bool
  | [] => true
  | s :: tail => !(tail.any (fun z => z == s)) && uniqueCodes tail

theorem distinct_of_check {xs : List Nat} (h : uniqueCodes xs = true) : Distinct xs := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    simp only [uniqueCodes,Bool.and_eq_true,Bool.not_eq_true] at h
    refine ⟨?_,ih h.2⟩
    intro hx
    have eq : xs.any (fun z => z == x) = true :=
      List.any_eq_true.mpr ⟨x,hx,by simp⟩
    have e := h.1
    rw [eq] at e
    contradiction

theorem distinct_of_images {α : Type} (f : α → Nat) {xs : List α}
    (h : Distinct (xs.map f)) : Distinct xs := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    change f x ∉ xs.map f ∧ Distinct (xs.map f) at h
    exact ⟨fun hx => h.1 (List.mem_map.mpr ⟨x,hx,rfl⟩),ih h.2⟩

/-- Разные числовые образы достаточны. Общая инъективность преобразования не требуется. -/
def stamp (s : String) : Nat := s.data.foldl (fun n c => 256 * n + c.toNat) 0

theorem no_duplicates : Distinct (certificates.map Certificate.position) := by
  rw [positions]
  exact distinct_of_images stamp (distinct_of_check (by rfl))

noncomputable def assessed : List (String × Trial) := certificates.map (fun c => (c.position,c.trial))

theorem all_checked : assessed.length = 272 ∧
    ∀ e ∈ assessed, e.2.Verified ∧ e.2.Sensitive := by
  refine ⟨by rw [assessed,List.length_map,count],?_⟩
  intro e h
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp h
  exact ⟨c.verified,c.sensitivity⟩

theorem both_variants (c : Certificate) (_ : c ∈ certificates) :
    c.trial.Disagrees c.intervention ∧ c.trial.Disagrees c.ruleChange :=
  ⟨c.rejectFirst,c.rejectSecond⟩

theorem per_position (code : String) (p : Trial) (h : (code,p) ∈ assessed) :
    (∃ a, p.model.admissible a) ∧ Consistency.JointlyRealizable p.model ∧
    Consistency.Compatible p.model ∧ p.Sensitive := by
  obtain ⟨v,s⟩ := all_checked.2 _ h
  exact ⟨v.inhabited,v.joint,v.consistent,s⟩

end Obligations.Audit.Trial272
