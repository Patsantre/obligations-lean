import Audit.BookCashForeign
import Audit.BookCashContractTests
namespace Obligations.Audit.BookCashOffsetTests
open BookCash BookCashTests BookCashRaceTests BookCashEstateTests
open BookCashSaleTests (sale)
open BookCashContractTests (j)

def advance : Security.Installments String String :=
  ⟨"аванс","К","Д",1,150,[⟨4,150⟩],by simp,[]⟩

def request : Offset String :=
  let schedule := Delay.Schedule.ofInstallments "возврат" "просрочка" advance 4 t
  let active := Setoff.Claim.ofInstallments "возврат" "рубль" advance
  {other := {duties := [⟨{schedule},true⟩]},
   basis := ⟨"возврат аванса",active.target,⟨1,0⟩,true⟩,
   notice := {id := "зачёт",declarant := "Д",recipient := "фонд",delivery := .received 4,
              orderInDay := 6,active,passive := (denominated d cash a (reg 300)).price}}

def expired := {request with notice.active.limitationExpired := .decided true ⟨3,0⟩}

def post (m : Offset String) (reading : AssignedSetoff.Reading) :=
  AssignedSetoff.assessOn (denominated d cash a (reg 300)) m.other m.basis m.notice
    reading (reg 300).evidence.awareness m.early

def view (m : Offset String) (reading : AssignedSetoff.Reading) :=
  (post m reading).toOption.join.map fun o => (o.retained,o.holderBefore,o.applied,o.holderRemaining)


def normalized (m : Offset String) (reading : AssignedSetoff.Reading) :=
  (post m reading).toOption.join

def primary := (normalized request .sarbash2016).get (by rfl)
def later := (normalized request .plenum54).get (by rfl)
def barred := (normalized expired .sarbash2016).get (by rfl)
def reduced (o : AssignedSetoff.Result String) := afterOffset (totals 300) o

def run (o : AssignedSetoff.Result String) :=
  (runShift d cash a (reg 300) sale (reduced o) u).toOption

def remaining (o : AssignedSetoff.Result String) :=
  (run o).bind fun state =>
    (estateBalance d cash a (reg 300) sale (reduced o) u state.1 h).toOption.map
      fun l => (state.1.account.remaining,l.afterPayments,l.recoverable)

def joint (m : Offset String) (reading : AssignedSetoff.Reading) (o : AssignedSetoff.Result String) :=
  ∃ state decision, secondPosition d days j refusalCase ∧
    withOffset d cash a z days (reg 300) [] questions cuts sale (contest 300) receipt
      (totals 300) u (some 16) true .protectedThirdParty report m reading o state decision h

theorem certified (m : Offset String) (reading : AssignedSetoff.Reading)
    (o : AssignedSetoff.Result String)
    (fresh : distinctNotice d cash (reg 300) (contest 300) u m)
    (dates : closedDates d cash (reg 300) sale (contest 300) u m h)
    (posted : post m reading = .ok (some o))
    (valid : orderly d cash (reg 300) sale (contest 300) (reduced o) u)
    (state : DebtAssumption.Running String String o.holderRemaining)
    (decision : DebtAssumption.Decision)
    (read : runShift d cash a (reg 300) sale (reduced o) u = .ok (state,decision))
    (active : decision.mode = .replacement) :
    joint m reading o := by
  obtain ⟨_,_,prev⟩ := BookCashRaceTests.combined
  refine ⟨state,decision,BookCashContractTests.together.1,?_⟩
  apply (withOffset_exact d cash a z days (reg 300) [] questions cuts sale (contest 300) receipt
    (totals 300) u (some 16) true .protectedThirdParty report m reading o state decision h admitted).mpr
  exact ⟨(resolve_exact d cash a z days (reg 300) [] questions cuts sale (contest 300) receipt
    admitted _ _ _ _ _).mpr prev,fresh,posted,valid,read,active,dates⟩

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

theorem primary_case : joint request .sarbash2016 primary := by
  let pair := (run primary).get (by rfl)
  exact certified request .sarbash2016 primary ⟨rfl,by decide,by decide,by decide⟩ (by decide) rfl (by decide)
    pair.1 pair.2 rfl rfl

theorem later_case : joint request .plenum54 later := by
  let pair := (run later).get (by rfl)
  exact certified request .plenum54 later ⟨rfl,by decide,by decide,by decide⟩ (by decide) rfl (by decide)
    pair.1 pair.2 rfl rfl

theorem barred_case : joint expired .sarbash2016 barred := by
  let pair := (run barred).get (by rfl)
  exact certified expired .sarbash2016 barred ⟨rfl,by decide,by decide,by decide⟩ (by decide) rfl (by decide)
    pair.1 pair.2 rfl rfl

example : view request .sarbash2016 = some (2000,700,0,700) ∧
    view request .plenum54 = some (2000,700,150,550) ∧
    view expired .plenum54 = some (2000,700,0,700) := ⟨rfl,rfl,rfl⟩

example : remaining primary = some (450,350,some 250) ∧
    remaining later = some (300,200,some 200) ∧ remaining barred = remaining primary :=
  ⟨rfl,rfl,rfl⟩

theorem allTogether :
    ∃ state decision, secondPosition d days j refusalCase ∧
      withOffset d cash a z days (reg 300) [] questions cuts sale (contest 300) receipt
        (totals 300) u (some 16) true .protectedThirdParty report request .sarbash2016
        primary state decision h ∧
      foreignLaw d cash a (reg 300) sale (totals 300) u primary state := by
  obtain ⟨state,decision,second,w⟩ := primary_case
  exact ⟨state,decision,second,w,foreign_all d cash a z days (reg 300) [] questions cuts sale
    (contest 300) receipt (totals 300) u (some 16) true .protectedThirdParty report request
    .sarbash2016 primary state decision h w⟩

def collision := {h with payments := [⟨request.notice.id,⟨9,1⟩,100⟩]}
example : distinctNotice d cash (reg 300) (contest 300) u request ∧
  datedEstate d cash sale (contest 300) u collision :=
  ⟨⟨rfl,by decide,by decide,by decide⟩,by decide⟩

example : ¬ closedDates d cash (reg 300) sale (contest 300) u request collision := by decide

end Obligations.Audit.BookCashOffsetTests
