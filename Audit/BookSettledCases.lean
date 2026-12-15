import Audit.BookSettledPaid
import Audit.BookSettledEmpty
namespace Obligations.Audit.BookEarlySale
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity LocalVariants BookReadings
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
open ParagraphSources
open PerformanceInKind BookFill BookFill.ChargeTests BookReadings
open Surety BookReadings BookSanctionTests BookChronology PerformanceActors Consistency
open BookPaymentLiabilityTests (c)
open BookCashBankTests (L over snd2 award2 rates check2)
open Origin
local notation "G" => securityBlock String
local notation "P" => snd2.suspension.get (by rfl)
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

local notation "H" => combineSource (guarantee String) (priceBlock String) (distinctPrice String)
  (guaranteeSource (L over) "кандидат" snd2.review P) (priceSource invoice true 50)

open BookCashContractTests (j)
local notation "M" => successionBlock String
variable (route : DebtPath String)
local notation "N" => combineSource G (pathBlock String) (pathApart String) H (pathRows route invoice j)
local notation "J" => pluralBlock groupCase
local notation "Y" => combineSource M (groupBlock groupCase) (groupApart groupCase) N (groupSource groupCase)
local notation "Z" => workBundle groupCase
local notation "U" => combineSource J (workBlock String) (workApart groupCase) Y (workSource repair)

local notation "E" => exchangeBundle groupCase
local notation "O" => combineSource Z (exchangeBlock String) (exchangeApart groupCase) U (exchangeSource returned)
local notation "K" => tillBundle groupCase (atCounter policy)
local notation "C" => combineSource E (tillBlock (atCounter policy)) (tillApart groupCase (atCounter policy)) O (tillSource (atCounter policy))

open PersonalLiquidationConsistency (Sequence)
open BookSuretyPayment
variable (part objected intact yes : Bool) (seq : Sequence)
local notation "F" => finish part objected intact yes seq
local notation "TT" => BookReadings.Terms.mk none IndependentGuarantee.AssignmentClause.prohibited

variable (e : Edit) (cash : Nat) (a : Damages.DefaultInterest.Accrued)
local notation "Q" => bill e a
local notation "D" => allocation e cash
variable (acct : BookFill.Collection String String (allocation e cash))

theorem contractFixed (other : DebtPath String) :
    (pathRows route invoice j).facts .contract = (pathRows other invoice j).facts .contract ∧
    (pathRows route invoice j).cut .contract = (pathRows other invoice j).cut .contract ∧
    (pathRows route invoice j).known .contract = (pathRows other invoice j).known .contract :=
  ⟨rfl,rfl,rfl⟩

def paidRows := settled101 limited Q TT 1500 100 c 1500 (before e 5) endDate 8 (limit e cash)
    (some 16) 40 staff (evidence true) none ordinary (pool e) cash 5 D (court e cash)
    provedIV enteredIV acct BookBankGap.actual none K C F (till_last groupCase (atCounter policy))

variable (aux : Distribution) (book : BookFill.Collection String String aux)
def emptyRows := empty91 limited Q TT 1500 100 c 1500 (before e 5) endDate 8 (limit e cash)
    (some 16) 40 staff (evidence true) none ordinary (pool e) cash 5 aux (court e cash)
    provedIV enteredIV book BookBankGap.actual none K C F (till_last groupCase (atCounter policy))

def paidCase :=
  ∃ a acct, TillLink (atCounter policy) (bill e a) ∧ (∃ z, Replay e cash a z D) ∧
    TitleOK limited D provedIV endDate enteredIV acct ∧ sameDocument limited D provedIV endDate enteredIV ∧
    linkData D 0 ∧ (¬ ∃ r, PathOK r ∧ pathLink r limited D provedIV 5 endDate enteredIV examined) ∧
    ∀ r, PathOK r → paidRows r part objected intact yes seq e cash a acct

def emptyCase :=
  ∃ a, TillLink (atCounter policy) (bill e a) ∧ (∃ z, Replay e cash a z D) ∧
    (D).remaining.surety = 0 ∧ transferReport D = some (false,"П",0) ∧
    ¬ ResaleOK limited D provedIV 5 endDate ∧ rebuild D = none ∧ ¬ documented D ∧
    ∀ r, PathOK r → ∀ d book, ResaleOK limited d provedIV 5 endDate →
      TitleOK limited d provedIV endDate enteredIV book → sameDocument limited d provedIV endDate enteredIV →
      emptyRows r part objected intact yes seq e cash a d book

theorem buildPaid (routeOK : PathOK route) (ok : verified e a) (live : cash < e.face - 100)
    (valid : TitleOK limited D provedIV endDate enteredIV acct)
    (doc : sameDocument limited D provedIV endDate enteredIV) :
    paidRows route part objected intact yes seq e cash a acct := by
  have acceptedBill := (BookEarlySale.valid e a).mpr ok
  have cap : 1500 ≤ principal limited := by rw [limited_run.2.2.2.2.2.1]; decide
  have base := BookFill.linked limited Q 1500 1500 cappedOut limited_run.1
    limited_run.2.1 limited_run.2.2.1 cap (linked e a)
  have dist := BookEarlySale.split e cash TT
  rw [(snapshot e).2] at dist
  unfold paidRows
  apply paid_certificate
  exact dated_certificate limited Q TT 1500 100 c 1500 (before e 5) endDate 8 (limit e cash)
    (some 16) 40 staff (evidence true) none ordinary (pool e) cash 5 D (court e cash)
    provedIV enteredIV acct BookBankGap.actual none K C F (till_last groupCase (atCounter policy))
    acceptedBill (by decide) cap base rfl rfl (fault_valid true) staff_link rfl (pre e) dist
    (credit e cash) staff_valid ((transfer e cash).mpr live) valid doc (legal route routeOK)
    (finish_ok part objected intact yes seq) ((fixed e a ok _).mpr rfl)
    ((difference_exact none).mpr trivial) rfl rfl limited_run.2.1 limited_run.2.2.1 (dueNow e cash)

theorem buildEmpty (routeOK : PathOK route) (ok : verified e a)
    (deal : ResaleOK limited aux provedIV 5 endDate)
    (valid : TitleOK limited aux provedIV endDate enteredIV book)
    (doc : sameDocument limited aux provedIV endDate enteredIV) :
    emptyRows route part objected intact yes seq e cash a aux book := by
  have acceptedBill := (BookEarlySale.valid e a).mpr ok
  have cap : 1500 ≤ principal limited := by rw [limited_run.2.2.2.2.2.1]; decide
  have base := BookFill.linked limited Q 1500 1500 cappedOut limited_run.1
    limited_run.2.1 limited_run.2.2.1 cap (linked e a)
  have dist := BookEarlySale.split e cash TT
  rw [(snapshot e).2] at dist
  exact empty_certificate limited Q TT 1500 100 c 1500 (before e 5) endDate 8 (limit e cash)
    (some 16) 40 staff (evidence true) none ordinary (pool e) cash 5 aux (court e cash)
    provedIV enteredIV book BookBankGap.actual none K C F (till_last groupCase (atCounter policy))
    acceptedBill (by decide) cap base rfl rfl (fault_valid true) staff_link rfl (pre e) D dist
    staff_valid deal valid doc (legal route routeOK)
    (finish_ok part objected intact yes seq) ((fixed e a ok _).mpr rfl)
    ((difference_exact none).mpr trivial) rfl rfl limited_run.2.1 limited_run.2.2.1 (dueNow e cash)

theorem paid101 :
    paidCase part objected intact yes seq e cash ↔ priced e ∧ 750 ≤ junior e cash ∧ junior e cash < 1000 := by
  constructor
  · rintro ⟨a,acct,_,rep,v,doc,_,no,_⟩
    have lo : ¬ junior e cash < 750 := by
      intro lt
      obtain ⟨r,_,ok,h⟩ := (rebuilt_iff e cash).mpr lt
      exact no ⟨r,ok,h⟩
    exact ⟨⟨a,((replay ..).mp rep).1⟩,Nat.le_of_not_lt lo,(document_iff ..).mp ⟨acct,v,doc⟩⟩
  rintro ⟨⟨a,ok⟩,lo,hi⟩
  obtain ⟨⟨acct,valid,doc⟩,zero,no⟩ := paidOff e cash lo hi
  have live := readyToSell e cash hi
  have counter : TillLink (atCounter policy) (bill e a) :=
    ⟨(counter_open policy (.inr (.inr rfl)) checked).checked,rfl,rfl,rfl⟩
  refine ⟨a,acct,counter,(replay ..).mpr ⟨ok,rfl⟩,valid,doc,zero,no,?_⟩
  intro route routeOK
  exact buildPaid _ _ _ _ _ _ _ _ _ _ routeOK ok live valid doc

theorem absent91 :
    emptyCase part objected intact yes seq e cash ↔ priced e ∧ junior e cash = 1000 := by
  constructor
  · rintro ⟨a,_,rep,zero,_⟩
    have upper := (amounts e cash).1
    have := (amounts e cash).2.1
    exact ⟨⟨a,((replay ..).mp rep).1⟩,by omega⟩
  rintro ⟨⟨a,ok⟩,h⟩
  obtain ⟨zero,no,gone⟩ := noResale e cash h
  have counter : TillLink (atCounter policy) (bill e a) :=
    ⟨(counter_open policy (.inr (.inr rfl)) checked).checked,rfl,rfl,rfl⟩
  refine ⟨a,counter,(replay ..).mpr ⟨ok,rfl⟩,zero,(emptyDocument _ zero).1,no,gone,
    fun doc => Nat.ne_of_lt ((document_iff ..).mp doc) h,?_⟩
  intro route routeOK aux book deal valid doc
  exact buildEmpty _ _ _ _ _ _ _ _ _ _ _ routeOK ok deal valid doc

end Obligations.Audit.BookEarlySale
