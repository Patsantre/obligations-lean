import Audit.CalendarGrid
import Audit.NoticeCalendarTests

namespace Obligations.Audit.CalendarGridTests
open NoticeCalendarTests NoticeDiagnosis CalendarGrid NoticeScenarioTests ThirdPartyTitleTests
open ClaimTransfer NoticeCalendar

def left : Observation String := ⟨⟨12,0⟩,.payee "продавец"⟩
def right : Observation String := ⟨⟨12,1⟩,.payee "плательщик"⟩
def limit (b : Bool) : Observation String := ⟨⟨14,0⟩,.timing ⟨12,1⟩ b⟩

theorem missed :
    diagnose dossier grid [left,right] = .incompatible ∧
    decideCase dossier [left,right] = .compatible := by
  have clean : Clean dossier := ⟨rfl,(EvidenceCopies.check_exact _).mp (by decide)⟩
  refine ⟨rfl, (CalendarGrid.exact _ _ clean).1.mpr ?_⟩
  refine ⟨[letter (.received ⟨12,1⟩),{secondLetter with delivery := .notDelivered}],?_,?_⟩
  · exact .delivered (n := letter .unproved) (d := ⟨12,1⟩) rfl rfl rfl
      (.missing (n := secondLetter) rfl .nil)
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl <;> exact (agrees ..).mp rfl

def paid : Case Nat Nat String Unit :=
  let row : Entry Nat (Posting Nat String Unit) := ⟨1,40,⟨11,3⟩,
    .payAllocated ⟨"покупатель","продавец",(),4000,false⟩ 0⟩
  {dossier with series.base.payments := [row]}

def verify (label : String) (actual expected : Verdict) : IO Unit := do
  unless actual = expected do throw (IO.userError label)

#eval show IO Unit from do
  verify "пропуск даты" (decideCase dossier [left,right]) .compatible
  verify "граница" (decideCase dossier [left,right,limit true]) .compatible
  verify "ошибка на границе" (decideCase dossier [left,right,limit false]) .incompatible
  verify "смена адресата" (decideCase dossier [firstView,laterView]) .incompatible
  verify "за пределами дела" (decideCase dossier [incomplete]) .unresolved
  verify "проводка" (decideCase paid [left,right]) .compatible

end Obligations.Audit.CalendarGridTests
