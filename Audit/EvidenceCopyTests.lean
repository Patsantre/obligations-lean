import Audit.EvidenceConflict
import Audit.RegistryCopies
import Audit.RegistryArchiveTests
import Audit.NoticeCopies
import Audit.NoticeScenarioTests

namespace Obligations.Audit.EvidenceCopyTests
open EvidenceCopies NoticeCopies NoticeScenarioTests ThirdPartyTitleTests

abbrev Mail := Copy Nat Nat String
def pending : Mail := (7,ThirdPartyTitleTests.letter .unproved)
def arrived : Mail := (7,ThirdPartyTitleTests.letter (.received ⟨13,0⟩))

def outcomesFor (copies : List Mail) :=
  let c := NoticeScenarios.replaceLetters chain (copies.map Prod.snd)
  (NoticeCopies.run copies c ⟨15,0⟩ {} [⟨12,0⟩,⟨13,0⟩]).map fun rows =>
    rows.map fun row => row.2.toOption.map fun o =>
      (o.advice.notifiedPayee,(o.dates.admits ⟨13,0⟩).toOption)

theorem duplicate_dates :
    (NoticeScenarios.scenarios ⟨15,0⟩ [⟨12,0⟩,⟨13,0⟩] [pending.2,pending.2]).length = 9 ∧
    outcomesFor [pending,pending] = some
      [some ("продавец",some true),some ("плательщик",some false),some ("плательщик",some true)] ∧
    (outcomesFor [pending,(8,pending.2)]).map List.length = some 9 := by
  exact ⟨rfl,rfl,rfl⟩

theorem confirmed :
    outcomesFor [pending,arrived] = some [some ("плательщик",some true)] ∧
    outcomesFor [arrived,pending] = outcomesFor [arrived] ∧
    outcomesFor [pending,(7,ThirdPartyTitleTests.letter (.deemed ⟨12,0⟩))] =
      some [some ("плательщик",some false)] := by
  exact ⟨rfl,rfl,rfl⟩

theorem conflicts :
    outcomesFor [arrived,(7,ThirdPartyTitleTests.letter (.received ⟨12,0⟩))] = none ∧
    outcomesFor [arrived,(7,ThirdPartyTitleTests.letter .notDelivered)] = none ∧
    outcomesFor [pending,(7,secondLetter)] = none ∧
    NoticeCopies.run [pending] chain ⟨15,0⟩ {} [] = none := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem diagnosis :
    let absent : Mail := (7,ThirdPartyTitleTests.letter .notDelivered)
    EvidenceConflict.disputed [pending,arrived,absent] =
      some (encode arrived,encode absent) ∧
    EvidenceConflict.disputed [pending,arrived] = none := by
  exact ⟨rfl,rfl⟩

namespace Money
open RegistryArchiveTests RegistryArchive ParagraphFields

abbrev Doc := Entry Nat Unit Nat
def row (x : Doc) : Report Unit (fun _ => Nat) := fun _ => x.value

theorem monotone : RegistryCopies.Monotone row := by
  rintro x y ⟨_,_,none|eq⟩ o ext k v h
  · simp [row,none] at h
  · exact ext k v (eq.trans h)

def audit (xs : List Doc) :=
  let a := file 3
  RegistryCopies.check xs row a (dated uses dates) [false,true] [()] (input a)

def doc (n : Option Nat) : Doc := ⟨31,(),n⟩

theorem amount_exact (xs : List Doc) :
    audit xs = (EvidenceCopies.check xs && xs.all fun x => x.value.getD 7 == 7) := by
  let a := file 3
  have clean : Clean [] a := ⟨rfl,(DocumentArchive.check_iff ..).mp (by decide)⟩
  have criterion := RegistryCopies.exact xs row a (dated uses dates) [false,true] [()]
    (input a) (fun b => Clean [] b ∧ Ready uses dates b) (fun _ => 0)
    (by intro i; cases i <;> decide) (by intro i; cases i; decide)
    (valid [] uses dates a clean (ready a)) monotone
  have eq : audit xs = true ↔ (EvidenceCopies.check xs && xs.all fun x => x.value.getD 7 == 7) = true := by
    unfold audit
    rw [criterion,Bool.and_eq_true,check_exact,consistent_iff,List.all_eq_true]
    constructor
    · rintro ⟨fit,⟨o,locals⟩,w,docs⟩
      have common := (common_iff [] uses dates a clean o).mp ⟨locals,w⟩
      have lo : 7 ≤ o () := ((limitsAt ..).mp (common true rfl)).1
      have hi : o () ≤ 7 := ((limitsAt ..).mp (common false rfl)).2
      refine ⟨fit,?_⟩
      intro x hx
      cases h : x.value with
      | none => rfl
      | some v =>
        have same : o () = v := docs x hx () v h
        have seven : v = 7 := same.symm.trans (Nat.le_antisymm hi lo)
        rw [seven]; rfl
    · rintro ⟨fit,all⟩
      have common : Common uses dates a (fun _ => 7) a.cut := by
        intro i _
        apply (limitsAt ..).mpr
        cases i <;> decide
      obtain ⟨locals,w⟩ := (common_iff [] uses dates a clean _).mpr common
      refine ⟨fit,(_,locals),w,?_⟩
      intro x hx k v hv
      have test := all x hx
      change x.value = some v at hv
      rw [hv] at test
      exact (eq_of_beq test).symm
  exact Bool.eq_iff_iff.mpr eq

theorem tests :
    audit [doc none,doc (some 7),doc (some 7)] = true ∧
    audit [doc (some 6)] = false ∧
    audit [doc (some 7),doc (some 8)] = false ∧
    audit [doc (some 7),⟨32,(),some 6⟩] = false := by
  simp only [amount_exact]
  decide

#eval show IO Unit from do
  unless audit [doc none,doc (some 7),doc (some 7)] &&
      !audit [doc (some 6)] && !audit [doc (some 7),doc (some 8)] &&
      !audit [doc (some 7),⟨32,(),some 6⟩] do
    throw (IO.userError "Ошибка совместной сверки документов и сумм")

end Money
end Obligations.Audit.EvidenceCopyTests
