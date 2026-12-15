import Audit.BookCashFixed
import Audit.BookCashTests

namespace Obligations.Audit.BookCashSuccessionTests
open BookCash BookCashTests ClaimTransfer FundedSeries FundedSearch NoticeDiagnosis
open ReceiptCalendar (Demand)
open BookRevaluation

def letter : Notice String String :=
  {deal := "событие",right := "поставка",sender := "К",addressedTo := "Д",
   namedCreditor := "плательщик",identifiesScope := true,form := .signedPaper,
   sent := ⟨3,1⟩,delivery := .received ⟨3,2⟩}

def first : Entry String (Posting String String Unit) :=
  ⟨"поставка","новому",⟨4,1⟩,.pay ⟨"Д","плательщик",(),1500,false⟩⟩
def second : Entry String (Posting String String Unit) :=
  ⟨"поставка","оставшееся",⟨4,2⟩,.payAllocated ⟨"Д","К",(),400,false⟩ 400⟩

def r : Register Nat String String :=
  {through := ⟨4,3⟩,copies := [(1,letter)],payments := [first,second]}

def h := history d cash a
def payee : Observation String := ⟨⟨4,3⟩,.payee "плательщик"⟩
def objection : Observation String := ⟨⟨4,3⟩,.timing ⟨3,3⟩ false⟩
def qs := [payee,objection]
def ds (n : Nat) : List Demand := [⟨⟨4,3⟩,n⟩]

theorem covers (n : Nat) : Covered qs (ds n) := by
  constructor
  · intro x mem
    simp [ds] at mem
    subst x
    exact ⟨_,.head _,rfl⟩
  · intro x mem
    simp [qs] at mem
    rcases mem with rfl|rfl <;> exact ⟨_,.head _,rfl⟩

theorem next : follows d cash z days r := ⟨rfl,by decide,rfl,rfl,rfl⟩


theorem received : BookCash.fixed r := by
  change ∀ n ∈ [letter], n.delivery ≠ .unproved
  intro n mem
  simp at mem
  subst n
  exact by decide

def stages : List Demand := [⟨⟨4,0⟩,0⟩,⟨⟨4,1⟩,0⟩,⟨⟨4,3⟩,0⟩]
def probes : List (Observation String) :=
  [⟨⟨4,0⟩,payee.question⟩,⟨⟨4,1⟩,payee.question⟩,payee,objection]

def amounts (t : Surety.Moment) : Balances :=
  match t.withinDay with
  | 0 => ⟨1000,2000,0,0⟩
  | 1 => ⟨0,2000,1000,500⟩
  | _ => ⟨0,1600,1400,500⟩

theorem three_dates : reported d cash a z days r [] probes stages (some 16) amounts := by
  apply (report_exact d cash a z days r [] probes stages admitted received _ _).mpr
  exact ⟨rfl,rfl⟩

def twice (t : Surety.Moment) : Balances :=
  if t.withinDay = 1 then ⟨0,1500,1500,0⟩ else amounts t

theorem no_double_credit : ¬ reported d cash a z days r [] probes stages (some 16) twice := by
  intro hit
  have wrong := ((report_exact d cash a z days r [] probes stages admitted received _ _).mp hit).2
  have no : stages.all (fun e => balancesAt d cash a r e.cut == some (twice e.cut)) = false := rfl
  rw [no] at wrong
  contradiction

theorem confirmed : certifiedResult d cash a z days r [] qs (ds 0) (some 16) := by
  apply (check_exact d cash a z days r [] qs (ds 0) admitted (some 16)).mp
  rfl

theorem together :
    ∃ o, refusalLaw d days refusalCase o ∧ joined d cash a z days r [] qs (ds 0) (some 16) := by
  obtain ⟨o,w⟩ := refusal d cash a z days refusalCase admitted separate
  exact ⟨o,w,confirmed.2.2⟩

theorem incompatible : ¬ joined d cash a z days r [] qs (ds 1) (some 16) := by
  intro hit
  have yes := (check_exact d cash a z days r [] qs (ds 1) admitted (some 16)).mpr
    ⟨next,covers _,hit⟩
  have no : BookCash.check d cash a z days r [] qs (ds 1) (some 16) = some false := rfl
  rw [no] at yes
  contradiction

def replay := {r with payments := [{first with id := "первый"}]}
def overlap := {r with payments := [{first with time := ⟨4,0⟩}]}
def collision := {r with payments := [{first with id := cash.receiptId}]}
def verify (r' : Register Nat String String) :=
  BookCash.check d cash a z days r' [] qs (ds 0)

example : verify r (some 15) = some false ∧ verify r (some 16) = some true ∧
    verify overlap (some 16) = none ∧ verify replay (some 16) = none ∧
    verify collision (some 16) = none ∧
    BookCash.check d cash a z days r [] qs [] (some 16) = none :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end Obligations.Audit.BookCashSuccessionTests
