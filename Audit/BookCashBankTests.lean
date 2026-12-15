import Audit.BookCashBank
import Audit.BookCashCloseTests

namespace Obligations.Audit.BookCashBankTests
open BookCash BookCashTests BookCashRaceTests BookCashEstateTests BookCashBondTests
open BookCashClosingTests (base closing)
open BookCashCloseTests (sample)
open BookCashSaleTests (sale)
open BookCashContractTests (j ready)
open BookCashOffsetTests (request)
open IndependentGuarantee BookBank

def indexed : BookBank.Contract String := ⟨"г","т","банк",400,true,500,130,0,{}⟩
def fixedAmount := {indexed with linked := false}
def over := {fixedAmount with paid := 450,consent := 420}

def L (bank : BookBank.Contract String) : Ledger String :=
  ⟨"наследник","фонд","поставка",10,290,bank⟩

def rates : GuarantorLiability.Interest :=
  {calendar := fun _ => ⟨.common,none,some 3650,none⟩,rounding := .agreedHalfUp}

def reportAt (l : Ledger String) (t : Surety.Moment) := (phase l t).toOption.join
def initial (l : Ledger String) := reportAt l (start l)
def resumed (l : Ledger String) := reportAt l (resume l)

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

def joint (bank : BookBank.Contract String) (v : GuarantorLiability.Award String String) :=
  bankLaw d cash a z days (reg 300) [] questions cuts sale (contest 300) receipt base request .sarbash2016 h capped j refusalCase closing bank rates sample v

theorem realize (bank : BookBank.Contract String) (v : GuarantorLiability.Award String String)
    (verified : BookBank.inspected (L bank) j.incoming rates v) : joint bank v := by
  apply (bank_exact d cash a z days (reg 300) [] questions cuts sale (contest 300) receipt base request .sarbash2016 h capped j refusalCase closing bank rates sample v
    admitted separate ready).mpr
  exact ⟨BookCashCloseTests.computed,verified⟩

def award0 := (damages (L indexed) rates).toOption.get (by rfl)
def fst0 := (initial (L indexed)).get (by rfl)
def snd0 := (resumed (L indexed)).get (by rfl)
theorem check0 : BookBank.inspected (L indexed) "кандидат" rates award0 :=
  ⟨⟨rfl,rfl,⟨⟨rfl,rfl,by decide,by decide,by decide⟩,⟨⟨"фонд",[]⟩,rfl⟩⟩,
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩,
    by decide,by intro posted; cases posted <;> rfl,rfl,
    ⟨fst0.review,fst0.suspension.get (by rfl),rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩,
    ⟨snd0.review,snd0.suspension.get (by rfl),rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩,
    rfl,⟨rfl,rfl,rfl,rfl,rfl⟩⟩

theorem case0 : joint indexed award0 := realize _ _ check0

def award1 := (damages (L fixedAmount) rates).toOption.get (by rfl)
def fst1 := (initial (L fixedAmount)).get (by rfl)
def snd1 := (resumed (L fixedAmount)).get (by rfl)
theorem check1 : BookBank.inspected (L fixedAmount) "кандидат" rates award1 :=
  ⟨⟨rfl,rfl,⟨⟨rfl,rfl,by decide,by decide,by decide⟩,⟨⟨"фонд",[]⟩,rfl⟩⟩,
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩,
    by decide,by intro posted; cases posted <;> rfl,rfl,
    ⟨fst1.review,fst1.suspension.get (by rfl),rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩,
    ⟨snd1.review,snd1.suspension.get (by rfl),rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩,
    rfl,⟨rfl,rfl,rfl,rfl,rfl⟩⟩

theorem case1 : joint fixedAmount award1 := realize _ _ check1

def award2 := (damages (L over) rates).toOption.get (by rfl)
def fst2 := (initial (L over)).get (by rfl)
def snd2 := (resumed (L over)).get (by rfl)
theorem check2 : BookBank.inspected (L over) "кандидат" rates award2 :=
  ⟨⟨rfl,rfl,⟨⟨rfl,rfl,by decide,by decide,by decide⟩,⟨⟨"фонд",[]⟩,rfl⟩⟩,
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩,
    by decide,by intro posted; cases posted <;> rfl,rfl,
    ⟨fst2.review,fst2.suspension.get (by rfl),rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩,
    ⟨snd2.review,snd2.suspension.get (by rfl),rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩,
    rfl,⟨rfl,rfl,rfl,rfl,rfl⟩⟩

theorem case2 : joint over award2 := realize _ _ check2

example : residual (L indexed) = 160 ∧ residual (L fixedAmount) = 270 ∧
    award0.interest = 1 ∧ award1.interest = 1 ∧ award2.interest = 0 ∧
    access (L over) = .closed ∧ reimburse (L over) = 420 ∧ borne (L over) = 30 ∧
    overlap (L over) = 290 := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Obligations.Audit.BookCashBankTests
