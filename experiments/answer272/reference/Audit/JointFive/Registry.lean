import Audit.JointFive.Baseline
import Audit.JointFive.ClockAccount
import Audit.JointFive.HistoryAccount
import Audit.JointFive.TransferAccount
import Audit.JointFive.LossAccount
import Audit.JointFive.OfferAccount

namespace Obligations.Audit.JointFive.Replay
open Trial272
set_option maxRecDepth 32768
set_option maxHeartbeats 180000000

/- Дела с изменённым способом расчёта. При иной области вопроса
обе проекции показываются отдельно. Срез, ключ и состав входов
унаследованы структурным обновлением записи. -/
def revisedP005 : Trial := {Priority.P005.trial with applyRules := enrichment}
def revisedP023 : Trial := {Terms.P023.trial with applyRules := partialOffer,independent := partArithmetic}
def revisedP081 : Trial := {Exchange.P081.trial with applyRules := reciprocal}
def revisedP098 : Trial := {SuretyForm.P098.trial with applyRules := form}
def revisedP100 : Trial := {SuretyScope.P100.trial with applyRules := loanPair}
def revisedP119 : Trial := {Promise.P119.trial with applyRules := Clockwise.P119}
def revisedP120 : Trial := {Promise.P120.trial with applyRules := Clockwise.P120}
def revisedP122 : Trial := {Promise.P122.trial with applyRules := Clockwise.P122}
def revisedP123 : Trial := {Promise.P123.trial with applyRules := Clockwise.P123}
def revisedP124 : Trial := {Autonomy.P124.trial with applyRules := Clockwise.P124}
def revisedP125 : Trial := {Autonomy.P125.trial with applyRules := Clockwise.P125}
def revisedP126 : Trial := {Autonomy.P126.trial with applyRules := Clockwise.P126}
def revisedP127 : Trial := {Revisions.P127.trial with applyRules := Clockwise.P127}
def revisedP128 : Trial := {Revisions.P128.trial with applyRules := Clockwise.P128}
def revisedP129 : Trial := {Revisions.P129.trial with applyRules := Clockwise.P129}
def revisedP130 : Trial := {Revisions.P130.trial with applyRules := Clockwise.P130}
def revisedP132 : Trial := {Pairing.P132.trial with applyRules := transfers}
def revisedP133 : Trial := {Present.P133.trial with applyRules := presentation,independent := timeArithmetic}
def revisedP140 : Trial := {Suspension.P140.trial with applyRules := Clockwise.P140}
def revisedP141 : Trial := {Suspension.P141.trial with applyRules := Clockwise.P141}
def revisedP142 : Trial := {Suspension.P142.trial with applyRules := Clockwise.P142}
def revisedP143 : Trial := {Suspension.P143.trial with applyRules := Clockwise.P143}
def revisedP144 : Trial := {Suspension.P144.trial with applyRules := Clockwise.P144}
def revisedP145 : Trial := {Exposure.P145.trial with applyRules := Clockwise.P145}
def revisedP147 : Trial := {Ending.P147.trial with applyRules := Clockwise.P147}
def revisedP148 : Trial := {Ending.P148.trial with applyRules := Clockwise.P148}
def revisedP149 : Trial := {Ending.P149.trial with applyRules := Clockwise.P149}
def revisedP171 : Trial := {Transfer.P171.trial with applyRules := senderBill}
def revisedP177 : Trial := {Transfer.P177.trial with applyRules := requirementsBill}
def revisedP205 : Trial := {WorkLoss.P205.trial with applyRules := commercial}
def revisedP212 : Trial := {Replace.P212.trial with applyRules := price}
def revisedP257 : Trial := {Transfer.P257.trial with applyRules := sizeBill}
def revisedP259 : Trial := {Transfer.P259.trial with applyRules := chronologyBill}

def compared : List (String × Trial) :=
  [("1.1/1",Conduct.P001.trial),
   ("1.1/2",Conduct.P002.trial),
   ("1.1/3",Conduct.P003.trial),
   ("1.2/1",Priority.P004.trial),
   ("1.2/2",revisedP005),
   ("1.2/3",Priority.P006.trial),
   ("1.3/1",Persons.P007.trial),
   ("1.3/2",Persons.P008.trial),
   ("1.3/3",Persons.P009.trial),
   ("1.4/1",Election.P010.trial),
   ("1.4/2",Election.P011.trial),
   ("1.5/§",Election.P012.trial),
   ("1.6/1",Repair.P013.trial),
   ("1.6/2",Repair.P014.trial),
   ("2.1/§",Ranks.P015.trial),
   ("2.2/1",Ranks.P016.trial),
   ("2.2/2",Ranks.P017.trial),
   ("2.2/3",Ranks.P018.trial),
   ("2.3/§",Costs.P019.trial),
   ("2.4/1",Terms.P020.trial),
   ("2.4/2",Terms.P021.trial),
   ("2.4/3",Terms.P022.trial),
   ("2.5/§",revisedP023),
   ("2.6/1",Receipt.P024.trial),
   ("2.6/2",Receipt.P025.trial),
   ("2.7/1",Payer.P026.trial),
   ("2.7/2",Payer.P027.trial),
   ("2.7/3",Payer.P028.trial),
   ("2.7/4",Payer.P029.trial),
   ("2.7/5",Payer.P030.trial),
   ("2.7/6",Payer.P031.trial),
   ("2.8/1",Maturity.P032.trial),
   ("2.8/2",Maturity.P033.trial),
   ("2.9/§",Maturity.P034.trial),
   ("2.10/1",Location.P035.trial),
   ("2.10/1/1",Location.P036.trial),
   ("2.10/1/2",Location.P037.trial),
   ("2.10/1/3",Location.P038.trial),
   ("2.10/1/4",Location.P039.trial),
   ("2.10/1/5",Location.P040.trial),
   ("2.10/1/6",Location.P041.trial),
   ("2.10/2",Location.P042.trial),
   ("2.11/1",Currency.P043.trial),
   ("2.11/2",Currency.P044.trial),
   ("2.11/3",Currency.P045.trial),
   ("2.12/1",Service.P046.trial),
   ("2.12/2",Service.P047.trial),
   ("2.13/§",Service.P048.trial),
   ("2.14/§",Service.P049.trial),
   ("2.15/1",Allocation.P050.trial),
   ("2.15/2",Allocation.P051.trial),
   ("2.15/3",Allocation.P052.trial),
   ("2.16/1",Selection.P053.trial),
   ("2.16/2",Selection.P054.trial),
   ("2.17/1",Selection.P055.trial),
   ("2.17/2",Selection.P056.trial),
   ("2.18/§",Fractions.P057.trial),
   ("2.19/1",Fractions.P058.trial),
   ("2.19/2",Fractions.P059.trial),
   ("2.20/1",Demand.P060.trial),
   ("2.20/2",Demand.P061.trial),
   ("2.21/§",Demand.P062.trial),
   ("2.22/1",Recourse.P063.trial),
   ("2.22/2",Recourse.P064.trial),
   ("2.22/3",Recourse.P065.trial),
   ("2.23/1",Claimants.P066.trial),
   ("2.23/2",Claimants.P067.trial),
   ("2.23/3",Claimants.P068.trial),
   ("2.23/4",Claimants.P069.trial),
   ("2.24/1",DepositRoute.P070.trial),
   ("2.24/1/1",DepositRoute.P071.trial),
   ("2.24/1/2",DepositRoute.P072.trial),
   ("2.24/1/3",DepositRoute.P073.trial),
   ("2.24/1/4",DepositRoute.P074.trial),
   ("2.24/1.1",DepositRoute.P075.trial),
   ("2.24/2",DepositAfter.P076.trial),
   ("2.24/3",DepositAfter.P077.trial),
   ("2.25/§",Exchange.P078.trial),
   ("2.26/1",Exchange.P079.trial),
   ("2.26/2",Exchange.P080.trial),
   ("2.26/3",revisedP081),
   ("2.26/4",Exchange.P082.trial),
   ("3.1/1",Backing.P083.trial),
   ("3.1/2",Backing.P084.trial),
   ("3.1/3",Backing.P085.trial),
   ("3.1/4",Backing.P086.trial),
   ("3.2/1",Penalties.P087.trial),
   ("3.2/2",Penalties.P088.trial),
   ("3.3/§",Penalties.P089.trial),
   ("3.4/1",Penalties.P090.trial),
   ("3.4/2",Penalties.P091.trial),
   ("3.5/1",Reduction.P092.trial),
   ("3.5/2",Reduction.P093.trial),
   ("3.5/3",Reduction.P094.trial),
   ("3.6/1",SuretyForm.P095.trial),
   ("3.6/2",SuretyForm.P096.trial),
   ("3.6/3",SuretyForm.P097.trial),
   ("3.7/§",revisedP098),
   ("3.8/1",SuretyScope.P099.trial),
   ("3.8/2",revisedP100),
   ("3.8/3",SuretyScope.P101.trial),
   ("3.8/4",SuretyScope.P102.trial),
   ("3.9/1",Plea.P103.trial),
   ("3.9/2",Plea.P104.trial),
   ("3.9/3",Plea.P105.trial),
   ("3.9/4",Plea.P106.trial),
   ("3.9/5",Plea.P107.trial),
   ("3.10/1",Subrogation.P108.trial),
   ("3.10/2",Subrogation.P109.trial),
   ("3.10/3",Subrogation.P110.trial),
   ("3.11/1",Warning.P111.trial),
   ("3.11/2",Warning.P112.trial),
   ("3.12/1",Discharge.P113.trial),
   ("3.12/2",Discharge.P114.trial),
   ("3.12/3",Discharge.P115.trial),
   ("3.12/4",Expiry.P116.trial),
   ("3.12/5",Expiry.P117.trial),
   ("3.12/6",Expiry.P118.trial),
   ("3.13/1",revisedP119),
   ("3.13/2",revisedP120),
   ("3.13/3",Promise.P121.trial),
   ("3.13/4",revisedP122),
   ("3.13/5",revisedP123),
   ("3.14/1",revisedP124),
   ("3.14/2",revisedP125),
   ("3.14/3",revisedP126),
   ("3.15/1",revisedP127),
   ("3.15/2",revisedP128),
   ("3.15/3",revisedP129),
   ("3.15/4",revisedP130),
   ("3.16/1",Pairing.P131.trial),
   ("3.16/2",revisedP132),
   ("3.17/§",revisedP133),
   ("3.18/1",Present.P134.trial),
   ("3.18/2",Present.P135.trial),
   ("3.19/1",Review.P136.trial),
   ("3.19/2",Review.P137.trial),
   ("3.19/3",Review.P138.trial),
   ("3.20/§",LossCurve.P139.trial),
   ("3.21/1",revisedP140),
   ("3.21/2",revisedP141),
   ("3.21/3",revisedP142),
   ("3.21/4",revisedP143),
   ("3.21/5",revisedP144),
   ("3.22/1",revisedP145),
   ("3.22/2",Exposure.P146.trial),
   ("3.23/1",revisedP147),
   ("3.23/2",revisedP148),
   ("3.23/3",revisedP149),
   ("3.24/1",Exposure.P150.trial),
   ("3.24/2",Exposure.P151.trial),
   ("3.25/1",Earnest.P152.trial),
   ("3.25/2",Earnest.P153.trial),
   ("3.25/3",Earnest.P154.trial),
   ("3.25/4",Earnest.P155.trial),
   ("3.26/1",Double.P156.trial),
   ("3.26/2",Double.P157.trial),
   ("3.27/1",Reserve.P158.trial),
   ("3.27/2",Reserve.P159.trial),
   ("3.27/3",Reserve.P160.trial),
   ("3.27/4",Reserve.P161.trial),
   ("3.28/§",Reserve.P162.trial),
   ("4.1/1",Title.P163.trial),
   ("4.1/2",Title.P164.trial),
   ("4.1/3",Title.P165.trial),
   ("4.1/4",Title.P166.trial),
   ("4.2/§",Portion.P167.trial),
   ("4.3/1",Portion.P168.trial),
   ("4.3/2",Portion.P169.trial),
   ("4.3/3",Portion.P170.trial),
   ("4.4/1",revisedP171),
   ("4.4/2",Letters.P172.trial),
   ("4.4/3",Letters.P173.trial),
   ("4.5/§",Letters.P174.trial),
   ("4.6/1",Insurance.P175.trial),
   ("4.6/2",Insurance.P176.trial),
   ("4.7/1",revisedP177),
   ("4.7/2",Assents.P178.trial),
   ("4.7/3",Assents.P179.trial),
   ("4.7/4",Assents.P180.trial),
   ("4.7/5",Assents.P181.trial),
   ("4.8/1",Future.P182.trial),
   ("4.8/2",Future.P183.trial),
   ("4.9/1",Formal.P184.trial),
   ("4.9/2",Formal.P185.trial),
   ("4.10/1",Trading.P186.trial),
   ("4.10/2",Trading.P187.trial),
   ("4.10/3",Trading.P188.trial),
   ("4.11/1",Seller.P189.trial),
   ("4.11/2",Seller.P190.trial),
   ("4.11/3",Seller.P191.trial),
   ("4.11/4",Seller.P192.trial),
   ("4.12/1",Takeover.P193.trial),
   ("4.12/2",Takeover.P194.trial),
   ("4.12/3",Takeover.P195.trial),
   ("4.12/4",Takeover.P196.trial),
   ("4.13/§",Takeover.P197.trial),
   ("4.14/1",PledgeMove.P198.trial),
   ("4.14/2",PledgeMove.P199.trial),
   ("4.14/3",PledgeMove.P200.trial),
   ("4.15/1",Succession.P201.trial),
   ("4.15/2",Succession.P202.trial),
   ("4.16/§",Succession.P203.trial),
   ("5.1/1",WorkLoss.P204.trial),
   ("5.1/2",revisedP205),
   ("5.1/3",WorkLoss.P206.trial),
   ("5.1/4",Opportunity.P207.trial),
   ("5.1/5",Opportunity.P208.trial),
   ("5.1/6",Opportunity.P209.trial),
   ("5.2/1",Replace.P210.trial),
   ("5.2/2",Replace.P211.trial),
   ("5.2/3",revisedP212),
   ("5.3/1",Recover.P213.trial),
   ("5.3/2",Recover.P214.trial),
   ("5.4/1",Interest.P215.trial),
   ("5.4/2",Interest.P216.trial),
   ("5.4/3",Interest.P217.trial),
   ("5.4/4",Charge.P218.trial),
   ("5.4/5",Charge.P219.trial),
   ("5.4/6",Charge.P220.trial),
   ("5.5/1",Machine.P221.trial),
   ("5.5/2",Machine.P222.trial),
   ("5.5/3",Machine.P223.trial),
   ("5.6/§",Remission.P224.trial),
   ("5.7/§",Remission.P225.trial),
   ("5.8/1",Additional.P226.trial),
   ("5.8/2",Additional.P227.trial),
   ("5.8/3",Additional.P228.trial),
   ("5.8/4",Additional.P229.trial),
   ("5.9/1",Ceilings.P230.trial),
   ("5.9/2",Ceilings.P231.trial),
   ("5.10/1",Fault.P232.trial),
   ("5.10/2",Fault.P233.trial),
   ("5.10/3",Fault.P234.trial),
   ("5.10/4",Fault.P235.trial),
   ("5.11/§",Actors.P236.trial),
   ("5.12/§",Actors.P237.trial),
   ("5.13/1",SharedFault.P238.trial),
   ("5.13/2",SharedFault.P239.trial),
   ("5.14/1",Hindrance.P240.trial),
   ("5.14/2",Hindrance.P241.trial),
   ("5.14/3",Hindrance.P242.trial),
   ("5.15/1",Hindrance.P243.trial),
   ("5.15/2",Hindrance.P244.trial),
   ("5.15/3",Hindrance.P245.trial),
   ("5.16/1",IndemnityCases.P246.trial),
   ("5.16/2",IndemnityCases.P247.trial),
   ("5.16/3",IndemnityCases.P248.trial),
   ("5.16/4",IndemnityCases.P249.trial),
   ("5.16/5",IndemnityCases.P250.trial),
   ("6.1/1",EndBook.P251.trial),
   ("6.1/2",EndBook.P252.trial),
   ("6.1/3",EndBook.P253.trial),
   ("6.2/1",ProofOfPayment.P254.trial),
   ("6.2/2",ProofOfPayment.P255.trial),
   ("6.3/§",ProofOfPayment.P256.trial),
   ("6.4/§",revisedP257),
   ("6.5/§",Veto.P258.trial),
   ("6.6/§",revisedP259),
   ("6.7/§",Veto.P260.trial),
   ("6.8/1",RepairDebt.P261.trial),
   ("6.8/2",RepairDebt.P262.trial),
   ("6.9/1",Waiver.P263.trial),
   ("6.9/2",Waiver.P264.trial),
   ("6.10/1",CanvasLoss.P265.trial),
   ("6.10/2",CanvasLoss.P266.trial),
   ("6.11/1",ExportBan.P267.trial),
   ("6.11/2",ExportBan.P268.trial),
   ("6.11/3",ExportBan.P269.trial),
   ("6.12/1",RemainingPart.P270.trial),
   ("6.12/2",RemainingPart.P271.trial),
   ("6.13/§",RemainingPart.P272.trial)]

def data (x : String × Trial) :=
  (x.1,x.2.key,x.2.width,x.2.docket)

/-- Полное равенство входов, в том числе порядка, индексов,
названий, фактов, обоих срезов и прочтений. -/
theorem same_inputs : compared.map data = assessed.map data := by
  apply Eq.trans (b := AuditBaseline.entries.map data)
  · simp only [compared,AuditBaseline.entries,data,List.map_cons,List.map_nil,revisedP005,revisedP023,revisedP081,revisedP098,revisedP100,revisedP119,revisedP120,revisedP122,revisedP123,revisedP124,revisedP125,revisedP126,revisedP127,revisedP128,revisedP129,revisedP130,revisedP132,revisedP133,revisedP140,revisedP141,revisedP142,revisedP143,revisedP144,revisedP145,revisedP147,revisedP148,revisedP149,revisedP171,revisedP177,revisedP205,revisedP212,revisedP257,revisedP259]
  · exact congrArg (List.map data) AuditBaseline.equalToAssessed

theorem codes : compared.map Prod.fst = certificates.map Certificate.position := by
  rfl

theorem no_repetition : Distinct (compared.map Prod.fst) := by
  rw [codes]
  exact no_duplicates

theorem coverage : compared.length = 272 ∧ (compared.map (fun x => x.2.docket.length)).foldl (· + ·) 0 = 2172 := by
  refine ⟨?_,?_⟩ <;> rfl

end Obligations.Audit.JointFive.Replay
