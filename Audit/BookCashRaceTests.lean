import Audit.BookCashRaceJoint
import Audit.BookCashSaleTests

namespace Obligations.Audit.BookCashRaceTests
open BookCash BookCashTests ClaimTransfer Priority
open BookCashSaleTests (sale)
open ReceiptCalendar (Demand)

def payment : Payment String Unit := ⟨"Д","другой фонд",(),700,false⟩
def raw : Entry String (Posting String String Unit) :=
  ⟨"поставка","платёж",⟨4,4⟩,.pay payment⟩

def adverse (n : Nat) : DebtorFinding String String :=
  ⟨"поставка","платёж","цессия","вторая","другой фонд",.established n,⟨4,5⟩⟩

def rival : Bid String String := ⟨"вторая","другой фонд",⟨2,0⟩,⟨4,2⟩,900⟩

def contest (n : Nat) : Contest String String :=
  ⟨800,[rival],[raw],[⟨"поставка","цессия","плательщик",.knew,⟨4,1⟩,⟨4,5⟩⟩],
    [adverse n],⟨4,6⟩⟩

def reg (n : Nat) := {BookCashSaleTests.r with
  payments := [{raw with event := .protectedAtOther "фонд" payment n}]}

def run (n : Nat) := race d cash a (reg n) sale (contest n)
def t : Surety.Moment := ⟨4,6⟩


def questions : List (NoticeDiagnosis.Observation String) :=
  [⟨⟨4,1⟩,.payee "плательщик"⟩,⟨t,.payee "фонд"⟩]
def cuts : List Demand := [⟨⟨4,1⟩,0⟩,⟨t,0⟩]
def receipt : BookCash.Receipt String String := ⟨"платёж",⟨4,4⟩,"другой фонд",700⟩
def report : Risk String String :=
  ⟨⟨"цессия","фонд",⟨4,1⟩,1000⟩,"другой фонд",700,true,false⟩

def assess (n : Nat) (x : Contest String String) :=
  BookCash.resolve d cash a z days (reg n) [] questions cuts sale x receipt (some 16) true
    .protectedThirdParty

def totals (n : Nat) : Totals := ⟨n,1000-n,n,0⟩

def undecided := {contest 300 with decisions := []}
def conflict := {contest 300 with decisions := [adverse 300,adverse 700]}
def concurrent := {contest 300 with rivals := [{rival with notBefore := ⟨4,1⟩}]}
def secondAware := {contest 300 with facts :=
  [⟨"поставка","цессия","другой фонд",.shouldHaveKnown,⟨4,2⟩,⟨4,6⟩⟩]}
def reversed := {report with assignorBears := false,recipientBears := true}


theorem combined :
    ∃ o, refusalLaw d days refusalCase o ∧
      verdict d cash a z days (reg 300) [] questions cuts sale (contest 300) receipt
        (some 16) true .protectedThirdParty report (totals 300) := by
  obtain ⟨o,w⟩ := refusal d cash a z days refusalCase admitted separate
  refine ⟨o,w,?_⟩
  apply (resolve_exact d cash a z days (reg 300) [] questions cuts sale (contest 300)
    receipt admitted _ _ _ _ _).mp
  rfl

theorem no_extra_debt (out : Totals) (hit : assess 300 (contest 300) report out = some true) :
    out.due + out.discharged = 1000 :=
  ((resolve_exact d cash a z days (reg 300) [] questions cuts sale (contest 300)
    receipt admitted _ _ _ _ _).mp hit).2.2.2.2.2.2

example : assess 700 (contest 700) report (totals 700) = some true ∧
    assess 0 (contest 0) report (totals 0) = some true ∧
    assess 300 secondAware reversed (totals 300) = some true ∧
    assess 300 secondAware report (totals 300) = some false := ⟨rfl,rfl,rfl,rfl⟩

example : assess 300 undecided report (totals 300) = none ∧
    assess 300 conflict report (totals 300) = none ∧
    assess 300 concurrent report (totals 300) = none ∧
    assess 300 (contest 700) report (totals 300) = some false ∧
    assess 300 (contest 300) report ⟨300,700,300,300⟩ = some false :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

end Obligations.Audit.BookCashRaceTests
