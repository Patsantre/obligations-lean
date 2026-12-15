import Audit.BookCashBondSolver
import Audit.BookCashSolverTests

namespace Obligations.Audit.BookCashBondTests
open BookCash BookCashTests BookCashRaceTests BookCashEstateTests
open BookCashSaleTests (sale)
open BookCashContractTests (j ready)
open BookCashOffsetTests (request expired primary barred joint collision)
open DebtAssumption

def pendingBond : Bond String :=
  {id := "поручительство",provider := "поручитель",ceiling := 600,priorPaid := 0,
   notice := some ⟨6,8,by decide⟩,permissions := []}

def assent : Permission String String :=
  ⟨pendingBond.id,(agreement cash sale u).ref,pendingBond.provider,sale.buyer,
    some [u.incoming],⟨6,2⟩,⟨6,2⟩,false⟩

def signedBond := {pendingBond with permissions := [assent]}
def capped := {signedBond with ceiling := 400,priorPaid := 50}
def silent := {pendingBond with notice := some ⟨6,6,by decide⟩}
def general := {signedBond with permissions := [{assent with debtors := none}]}
def unseen := {signedBond with permissions := [{assent with known := ⟨8,0⟩}]}
def pleaded := {signedBond with limitation := .expiryPleadedBySurety}
def late := {silent with permissions := [{assent with effective := ⟨7,0⟩,known := ⟨7,0⟩}]}

def examine (t : Proposal String) (k : Bond String) := inspectBond d cash a (reg 300) sale u t k
def original : Proposal String :=
  let pair := (BookCashOffsetTests.run primary).get (by rfl)
  ⟨true,.protectedThirdParty,report,totals 300,primary,pair.1,pair.2⟩
def revised : Proposal String :=
  let pair := (BookCashOffsetTests.run BookCashOffsetTests.later).get (by rfl)
  ⟨true,.protectedThirdParty,report,totals 300,BookCashOffsetTests.later,pair.1,pair.2⟩

def bondPayment : List (ClaimTransfer.Entry String (Posting String String Unit)) :=
  [⟨"поставка","поручитель уплатил",⟨6,3⟩,
    .external ⟨signedBond.provider,"фонд",(),60,.priorSurety signedBond.id u.incoming⟩⟩]

def paidPlan := {u with journal := u.journal ++ bondPayment}

def paid : Proposal String :=
  let pair := (runShift d cash a (reg 300) sale (BookCashOffsetTests.reduced primary) paidPlan).toOption.get (by rfl)
  ⟨true,.protectedThirdParty,report,totals 300,primary,pair.1,pair.2⟩

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

theorem reached (plan : Shift String String) (mode : AssignedSetoff.Reading)
    (o : AssignedSetoff.Result String) (k : Bond String)
    (state : Running String String o.holderRemaining) (decision : Decision)
    (status : Support) (n : Nat)
    (fresh : distinctNotice d cash (reg 300) (contest 300) plan request)
    (posted : BookCashOffsetTests.post request mode = .ok (some o))
    (valid : orderly d cash (reg 300) sale (contest 300) (BookCashOffsetTests.reduced o) plan)
    (read : runShift d cash a (reg 300) sale (BookCashOffsetTests.reduced o) plan = .ok (state,decision))
    (active : decision.mode = .replacement)
    (dates : closedDates d cash (reg 300) sale (contest 300) plan request h)
    (checked : inspectBond d cash a (reg 300) sale plan
      ⟨true,.protectedThirdParty,report,totals 300,o,state,decision⟩ k = some (status,n)) :
    solveBond d cash a z days (reg 300) [] questions cuts sale (contest 300) receipt plan request mode h k =
      some (⟨true,.protectedThirdParty,report,totals 300,o,state,decision⟩,status,n) := by
  let t : Proposal String := ⟨true,.protectedThirdParty,report,totals 300,o,state,decision⟩
  have yes : solution d cash a z days (reg 300) [] questions cuts sale (contest 300) receipt plan (some 16) request mode h t := by
    obtain ⟨_,_,prev⟩ := BookCashRaceTests.combined
    exact (withOffset_exact d cash a z days (reg 300) [] questions cuts sale (contest 300) receipt (totals 300) plan (some 16) true .protectedThirdParty
      report request mode o state decision h admitted).mpr
      ⟨(resolve_exact d cash a z days (reg 300) [] questions cuts sale (contest 300) receipt admitted _ _ _ _ _).mpr prev,fresh,posted,valid,read,active,dates⟩
  apply (solveBond_exact d cash a z days (reg 300) [] questions cuts sale (contest 300) receipt plan request mode h t k j refusalCase admitted separate ready status n).mpr
  exact ⟨some 16,⟨yes,BookCashContractTests.together.1,foreign_all d cash a z days (reg 300) [] questions cuts sale (contest 300) receipt (totals 300)
    plan (some 16) true .protectedThirdParty report request mode o state decision h yes⟩,
    (inspect_exact d cash a z days (reg 300) [] questions cuts sale (contest 300) receipt plan (some 16) request mode h t k yes status n).mp checked⟩

theorem primary_case :
    solveBond d cash a z days (reg 300) [] questions cuts sale (contest 300) receipt u request .sarbash2016 h signedBond = some (original,.incoming,450) :=
  reached u .sarbash2016 primary signedBond original.state original.decision .incoming 450
    (by decide) rfl (by decide) rfl rfl (by decide) rfl

theorem alternate_case :
    solveBond d cash a z days (reg 300) [] questions cuts sale (contest 300) receipt u request .plenum54 h signedBond = some (revised,.incoming,300) :=
  reached u .plenum54 BookCashOffsetTests.later signedBond revised.state revised.decision .incoming 300
    (by decide) rfl (by decide) rfl rfl (by decide) rfl

theorem payment_case :
    solveBond d cash a z days (reg 300) [] questions cuts sale (contest 300) receipt paidPlan request .sarbash2016 h capped = some (paid,.incoming,290) ∧
    paid.state.account.remaining = 390 ∧ bondAvailable cash paidPlan paid capped = 290 :=
  ⟨reached paidPlan .sarbash2016 primary capped paid.state paid.decision .incoming 290
    (by decide) rfl (by decide) rfl rfl (by decide) rfl,rfl,rfl⟩

example : examine original pendingBond = some (.awaitingSurety,0) ∧
    examine original general = some (.awaitingSurety,0) ∧ examine original silent = some (.ended,0) ∧
    examine original late = some (.ended,0) ∧ examine original pleaded = some (.incoming,0) ∧
    examine original unseen = none ∧ protection d cash a (reg 300) sale u original unseen = .error .evidence ∧
    examine original capped = some (.incoming,350) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Obligations.Audit.BookCashBondTests
