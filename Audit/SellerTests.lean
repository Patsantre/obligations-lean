import Audit.SellerJoint
import Audit.SellerSearch
import Audit.ResidualInterestTests

namespace Obligations.Audit.SellerTests
open Consistency RecipientPayment ThirdPartyPayment DesignatedPayment PaymentAllocation
open FundedSeries SellerSearch
open ResidualInterestTests.Actors (src)
open ResidualInterestTests.LossCases (exactQuery)

def sales : Sales String String String :=
  ⟨"К","Д",⟨"поставка","А",10,1,.penaltyOnly⟩,⟨"второй","Б",7,1,.unsecured⟩,by decide⟩

def tender : Tender sales :=
  ⟨.first,"К",{basis := .simplePaperFromAgent,identityProvedOn := some 1}⟩

def transfer : ThirdPayment tender where
  file := ⟨⟨sales.opening,{},{}⟩,⟨⟨2,500⟩,.authorized,none⟩⟩
  payer := "Т"
  distinctFromDebtor := by decide
  distinctFromCreditor := by decide
  offer := ⟨.money true,.creditorKnewOrShouldKnow,.absent,false,true⟩
  isMoney := ⟨true,rfl⟩
  internalBasis := .statutoryTransfer

def h : ThirdPartyClaims.History tender Unit Nat :=
  ⟨⟨⟨transfer,.independentUncompensatedInterest⟩,4,none,false,"основание","первый","переход"⟩,
    ⟨fun _ n => n = 2,fun _ _ => False,fun cash n => cash.day ≤ n⟩,⟨True,False,False⟩,.limitationPleaded⟩

def book : Register String String String := {through := ⟨4,0⟩,copies := []}

def paid (who : String) (kept : Nat) : Register String String String :=
  {book with payments := [⟨"поставка","второй платёж",⟨2,8⟩,
    .payAllocated ⟨"Д",who,(),500,false⟩ kept⟩]}

def query (i : Nat) := exactQuery 12 1 (13+i) i
def run (r : Register String String String) (i : Nat) :=
  compute h r [] [] src "товар" "рубль" (query i) 12

def result (r : Register String String String) (n : Nat) :=
  (run r n).map fun u => (u.seller,u.successor,u.discharged,u.charges.interest,u.toSeller)

def late : Register String String String :=
  {book with payments := [⟨"поставка","последний",⟨4,0⟩,
    .payAllocated ⟨"Д","К",(),500,false⟩ 500⟩]}

def invalid : Register String String String :=
  {book with payments := [⟨"поставка","ошибка",⟨2,8⟩,
    .payAllocated ⟨"Д","К",(),500,false⟩ 501⟩]}

def reused : Register String String String :=
  {book with payments := [⟨"поставка","первый",⟨2,8⟩,
    .payAllocated ⟨"Д","К",(),500,false⟩ 500⟩]}

theorem examples :
    result book 2 = some (500,500,0,2,515) ∧
    result (paid "К" 500) 1 = some (0,500,500,1,14) ∧
    result (paid "Т" 0) 2 = some (500,0,500,2,515) ∧
    result late 2 = some (0,500,500,2,15) := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem boundaries :
    result (paid "К" 500) 2 = none ∧ result (paid "Т" 0) 1 = none ∧
    read h invalid [] [] src "товар" "рубль" (query 2) = .error .principal ∧
    read h reused [] [] src "товар" "рубль" (query 2) = .error .scope ∧
    read h book [] [] src "чужой" "рубль" (query 2) = .error .scope ∧
    read h {book with through := ⟨3,0⟩} [] [] src "товар" "рубль" (query 2) = .error .time := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

def stated (r : Register String String String) (i : Nat) :=
  Total h r [] [] src "товар" "рубль" (query i) 12

theorem nonempty : stated book 2 ⟨500,500,0,⟨2,12,1⟩⟩ ∧
    stated (paid "К" 500) 1 ⟨0,500,500,⟨1,12,1⟩⟩ ∧
    stated (paid "Т" 0) 2 ⟨500,0,500,⟨2,12,1⟩⟩ := by
  unfold stated
  rw [← compute_iff,← compute_iff,← compute_iff]
  exact ⟨rfl,rfl,rfl⟩

theorem no_double_count :
    ¬ stated (paid "Т" 0) 2 ⟨0,0,1000,⟨2,12,1⟩⟩ := by
  intro wrong
  have e := SellerSearch.unique _ _ _ _ _ _ _ _ _ _ _ nonempty.2.2 wrong
  contradiction

def letter : ClaimTransfer.Notice String String :=
  {deal := "переход",right := "поставка",sender := "К",addressedTo := "Д",
   namedCreditor := "Т",identifiesScope := true,form := .signedPaper,
   sent := ⟨2,1⟩,delivery := .received ⟨2,2⟩}

def disputed : Register String String String :=
  {book with
    copies := [("письмо",letter)],
    payments := [⟨"поставка","после письма",⟨2,8⟩,
      .payAllocated ⟨"Д","К",(),4,false⟩ 0⟩]}

def choice (x : Nat) (id : String) := if id = "после письма" then x else 0
def joint (x : Nat) :=
  SellerJoint.Realized h disputed [] [letter] src "товар" "рубль" (query 2) 12
    ⟨500,500,0,⟨2,12,1⟩⟩ (choice x)

set_option maxRecDepth 4096 in
theorem choices (x : Nat) : joint x ↔ x ≤ 4 := by
  let b := FundedSeries.book h disputed
  let cuts := SellerDays.cutoff h disputed
  let check (j : SellerDays.Day h disputed) :=
    (TurnoverCalendar.ledger b [letter] (cuts j)).toOption.map
      (fun z => (PairTurnover.slice b.series.base z).atOld)
  let lot : ClaimTransfer.AtOld := {misdirected := 4,possibleAssigned := 4}
  have same (j : SellerDays.Day h disputed) :
      check j = some [("после письма",lot)] := by
    obtain ⟨k,lo,hi⟩ := j
    change 2 ≤ k at lo
    change k ≤ 4 at hi
    have e : k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases e with rfl|rfl|rfl <;> rfl
  have within : SharedReceipts.respects (ReceiptCalendar.classify b []) (choice x)
      [("после письма",lot)] ↔ x ≤ 4 := by
    have unknown : ReceiptCalendar.classify b [] "после письма" = none := rfl
    simp [SharedReceipts.respects,SharedReceipts.within,unknown,choice,lot]
  unfold joint
  rw [SellerJoint.exact]
  constructor
  · rintro ⟨done,valid⟩
    have support := (SellerSearch.statement ..).mp ((SellerSearch.compute_iff ..).mp done).1
    let j := SellerDays.last h disputed support.2.2.1.1.2.2.1
    obtain ⟨_,_,z,_,e,_⟩ := support.2.2.1.1.2.2.2.2.2 j
    have ok := valid j z e
    have rows := same j
    dsimp only [check] at rows
    change TurnoverCalendar.ledger b [letter] (cuts j) = .ok z at e
    rw [e] at rows
    have eq : (PairTurnover.slice b.series.base z).atOld = [("после письма",lot)] := Option.some.inj rows
    exact within.mp (eq ▸ ok)
  · intro le
    refine ⟨rfl,?_⟩
    intro j z run
    have rows := same j
    dsimp only [check] at rows
    change TurnoverCalendar.ledger b [letter] (cuts j) = .ok z at run
    rw [run] at rows
    have eq : (PairTurnover.slice b.series.base z).atOld = [("после письма",lot)] := Option.some.inj rows
    exact eq.symm ▸ within.mpr le

end Obligations.Audit.SellerTests
