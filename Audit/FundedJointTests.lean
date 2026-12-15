import Audit.FundedSearch
import Audit.FundedCalendarTests

namespace Obligations.Audit.FundedJointTests
open FundedCalendarTests FundedSearch NoticeDiagnosis ClaimTransfer
open ReceiptCalendar (Demand)
open ThirdPartyTitleTests NoticeScenarioTests

def fixed : FundedSeries.Register Nat Nat String :=
  {r with copies := [(7,letter (.received ⟨11,2⟩)),
    (8,{secondLetter with delivery := .received ⟨13,0⟩})]}

def first : Observation String := ⟨⟨11,4⟩,.payee "плательщик"⟩
def finalView : Observation String := ⟨⟨14,0⟩,.payee "фонд"⟩
def objection : Observation String := ⟨⟨14,0⟩,.timing ⟨11,2⟩ true⟩
def questions := [first,finalView,objection]
def claims (n : Nat) : List Demand := [⟨⟨11,4⟩,2⟩,⟨⟨14,0⟩,n⟩]

theorem sameCuts (n : Nat) : Covered questions (claims n) := by
  constructor
  · intro d m
    simp [claims] at m
    rcases m with rfl|rfl
    · exact ⟨first,.head _,rfl⟩
    · exact ⟨finalView,.tail _ (.head _),rfl⟩
  · intro q m
    simp [questions] at m
    rcases m with rfl|rfl|rfl
    · exact ⟨_,.head _,rfl⟩
    · exact ⟨_,.tail _ (.head _),rfl⟩
    · exact ⟨_,.tail _ (.head _),rfl⟩

theorem joint : Confirmed h fixed [] questions (claims 1) := by
  apply (FundedSearch.exact _ _ _ _ _ (sameCuts 1)).mp
  rfl

theorem conflict : ¬ Confirmed h fixed [] questions (claims 2) := by
  intro hit
  have yes := (FundedSearch.exact _ _ _ _ _ (sameCuts 2)).mpr hit
  have no : FundedCalendar.test h fixed [] questions (claims 2) = some false := rfl
  rw [no] at yes
  contradiction

end Obligations.Audit.FundedJointTests
