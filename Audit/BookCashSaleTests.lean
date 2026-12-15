import Audit.BookCashSaleCheck
import Audit.BookCashSuccessionTests

namespace Obligations.Audit.BookCashSaleTests
open BookCash BookCashTests ClaimTransfer Formality FundedSeries NoticeDiagnosis
open ReceiptCalendar (Demand)
open BookCashSuccessionTests (letter)
open BookRevaluation

def ref : Reference String String :=
  ⟨"поставка","цессия","плательщик","фонд",none⟩
def entry : RegistryEntry String String := ⟨ref,"реестр",.registered,⟨4,2⟩⟩
def facts : FileFacts String String :=
  {source := "поставка",originalForm := some .written,originalRegistry := some "реестр",
   agreed := ⟨2,0⟩,completeThrough := ⟨4,6⟩,instruments := [⟨ref,⟨2,0⟩,⟨2,0⟩,.paper true⟩]}
def sale : BookCash.Sale String String :=
  ⟨"цессия","фонд",⟨0,0⟩,⟨4,1⟩,true,none,facts,
   ⟨"третье лицо","поставка","поставка",⟨4,5⟩,.neitherKnewNorShouldKnow⟩,"реестр"⟩

def nextLetter : Notice String String :=
  {letter with deal := "цессия",sender := "плательщик",namedCreditor := "фонд", sent := ⟨4,2⟩,delivery := .received ⟨4,3⟩}
def base : FundedSeries.Register Nat String String :=
  {through := ⟨4,6⟩,copies := [(1,letter),(2,nextLetter)],
   payments := [⟨"поставка","фонду",⟨4,4⟩,.pay ⟨"Д","фонд",(),700,false⟩⟩]}
def r := {base with later := [resale d cash a base sale]}
def qs : List (Observation String) :=
  [⟨⟨4,1⟩,.payee "плательщик"⟩,⟨⟨4,5⟩,.payee "фонд"⟩]
def ds : List Demand := [⟨⟨4,1⟩,0⟩,⟨⟨4,5⟩,0⟩]
def registered := {sale with facts := {facts with entries := [entry]}}

theorem delivery : BookCash.fixed r := by
  change ∀ n ∈ [letter,nextLetter], n.delivery ≠ .unproved
  intro n mem
  simp at mem
  rcases mem with rfl|rfl <;> decide

theorem ok : scope d cash a r sale := by
  refine ⟨by decide,by decide,rfl,rfl,rfl,rfl,rfl,rfl,rfl,by decide,by decide,by decide,rfl,?_,?_⟩
  · intro e mem
    cases mem
  · exact ⟨_,_,rfl,rfl,rfl⟩


theorem recorded : scope d cash a r registered := by
  refine ⟨by decide,by decide,rfl,rfl,rfl,rfl,rfl,rfl,rfl,by decide,by decide,by decide,rfl,?_,?_⟩
  · intro e mem _
    change e ∈ [entry] at mem
    simp at mem
    subst e
    rfl
  · exact ⟨_,_,rfl,rfl,rfl⟩

theorem unregistered :
    transfer d cash a z days r [] qs ds sale (some 16) true .protectedThirdParty := by
  apply (transfer_exact d cash a z days r [] qs ds sale admitted delivery ok _ _ _).mpr
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem registry :
    transfer d cash a z days r [] qs ds registered (some 16) true .registered := by
  apply (transfer_exact d cash a z days r [] qs ds registered admitted delivery recorded _ _ _).mpr
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem no_consent :
    ¬ transfer d cash a z days r [] qs ds sale (some 16) false .protectedThirdParty := by
  intro hit
  have wrong := ((transfer_exact d cash a z days r [] qs ds sale admitted delivery ok _ _ _).mp hit).2.1
  contradiction

theorem not_registered :
    ¬ transfer d cash a z days r [] qs ds sale (some 16) true .registered := by
  intro hit
  have wrong := ((transfer_exact d cash a z days r [] qs ds sale admitted delivery ok _ _ _).mp hit).2.2.2.1
  have correct : result d cash a r sale = .ok .protectedThirdParty := rfl
  rw [correct] at wrong
  cases wrong

def totals (t : Surety.Moment) : Balances :=
  if t.withinDay = 1 then ⟨1000,2000,0,0⟩ else ⟨300,2000,700,0⟩

theorem account : reported d cash a z days r [] qs ds (some 16) totals := by
  apply (report_exact d cash a z days r [] qs ds admitted delivery _ _).mpr
  exact ⟨rfl,rfl⟩

theorem allTogether :
    ∃ o, refusalLaw d days refusalCase o ∧
      transfer d cash a z days r [] qs ds sale (some 16) true .protectedThirdParty := by
  obtain ⟨o,w⟩ := refusal d cash a z days refusalCase admitted separate
  exact ⟨o,w,unregistered⟩

def approved := {sale with consent := some ⟨"цессия","Д","фонд",⟨4,1⟩⟩}
def late := {sale with consent := some ⟨"цессия","Д","фонд",⟨4,2⟩⟩}
def lateRegistry := {sale with facts := {facts with entries := [{entry with time := ⟨4,6⟩}]}}
def variant (c : BookCash.Sale String String) := {base with later := [resale d cash a base c]}
def unresolved := {r with copies := [(1,letter),(2,{nextLetter with delivery := .unproved})]}
def checkVariant (c : BookCash.Sale String String) :=
  verifySale d cash a z days (variant c) [] qs ds c (some 16)

theorem consent_effect :
    transfer d cash a z days (variant approved) [] qs ds approved (some 16) false .protectedThirdParty :=
  ((verify_exact d cash a z days (variant approved) [] qs ds approved admitted
    (some 16) false .protectedThirdParty).mp rfl).2.2

example : checkVariant late true .protectedThirdParty = some true ∧
    checkVariant late false .protectedThirdParty = some false ∧
    checkVariant lateRegistry true .protectedThirdParty = some true ∧
    checkVariant lateRegistry true .registered = some false ∧
    checkVariant registered true .registered = some true ∧
    verifySale d cash a z days unresolved [] qs ds sale (some 16) true .protectedThirdParty = none ∧
    verifySale d cash a z days r [] qs ds approved (some 16) false .protectedThirdParty = none :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Obligations.Audit.BookCashSaleTests
