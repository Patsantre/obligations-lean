import Audit.AssignedPosting
import Audit.SellerBar
import Audit.SellerSetoff
import Audit.SellerTests

namespace Obligations.Audit.SellerSetoffTests
open SellerSetoff SellerTests
open ResidualInterestTests.Actors (src)
open AssignedSetoff (Reading)

def advance : Security.Installments String String :=
  ⟨"аванс","К","Д",1,300,[⟨3,300⟩],by simp,[]⟩

def request : Request String :=
  let schedule := Delay.Schedule.ofInstallments "возврат" "просрочка" advance 4 ⟨4,0⟩
  let active := Setoff.Claim.ofInstallments "возврат" "рубль" advance
  {other := {duties := [⟨{schedule},true⟩]}
   basis := ⟨"возврат аванса",active.target,⟨1,0⟩,true⟩
   notice := {id := "зачёт",declarant := "Д",recipient := "Т",delivery := .received 4,
              active,passive := (price h book [] "товар" "рубль").price}}

def notified := {book with copies := [("письмо",letter)]}

noncomputable def trial (r : FundedSeries.Register String String String) (xs : FundedApplications.Input String String)
    (a : Request String) (mode := Reading.sarbash2016) :=
  (SellerSetoff.run h r [] xs src "товар" "рубль" (query 2) 12 a mode).map fun (u,o) =>
    (u.toSeller,o.retained,o.holderBefore,o.applied,o.holderRemaining,u.discharged)

set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

theorem results :
    trial book [] request = some (515,500,500,300,200,0) ∧
    trial notified [letter] request = some (515,500,500,0,500,0) ∧
    trial notified [letter] request .plenum54 = some (515,500,500,300,200,0) ∧
    trial (paid "Т" 0) [] request = some (515,500,0,0,0,500) := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem boundaries :
    trial book [] {request with notice := {request.notice with id := "первый"}} = none ∧
    trial book [] {request with notice := {request.notice with delivery := .received 3}} = none ∧
    trial book [] {request with notice := {request.notice with delivery := .received 5}} = none ∧
    trial book [] {request with notice := {request.notice with passive :=
      (price h book [] "товар" "евро").price}} = none := by
  exact ⟨rfl,rfl,rfl,rfl⟩

def barred := {request with notice := {request.notice with active :=
  {request.notice.active with limitationExpired := .decided true ⟨3,0⟩}}}

noncomputable def checked (mode : Reading) :=
  (SellerBar.check h book [] [] src "товар" "рубль" (query 2) 12 barred mode).map
    fun (_,o) => (o.applied,o.holderRemaining)

theorem noExtinction :
    checked .sarbash2016 = some (0,500) ∧ checked .plenum54 = some (0,500) := by
  exact ⟨rfl,rfl⟩

def old : Discharge.Record String String :=
  ⟨request.notice.active.target,"архив",⟨3,0⟩,.part ⟨0,300⟩,.decided true ⟨3,0⟩,.setoff request.notice.id⟩
def stale := {barred with other := {barred.other with records := [old]}, basis := {barred.basis with established := false}}
noncomputable def inspectOld (a : Request String) :=
  (SellerSetoff.run h book [] [] src "товар" "рубль" (query 2) 12 a).map fun (_,o) =>
    (o.applied,SetoffPostingConsistency.volume a.notice.id o.ledger.book.records)

def unrelated := {old with id := "иной документ",ground := .setoff "другое заявление"}
def multiple := {stale with other := {stale.other with records := [old,unrelated]}}

/-- В прежней ветви без установленного основания получалось (0,300).
Проверяем также сохранение чужой записи и замену прежних строк новой парой. -/
theorem replay :
    inspectOld stale = some (0,0) ∧
    inspectOld {stale with basis := barred.basis} = some (0,0) ∧
    inspectOld {request with other := stale.other} = some (300,600) ∧
    ((SellerSetoff.run h book [] [] src "товар" "рубль" (query 2) 12 multiple).map
      fun (_,o) => o.ledger.book.records) = some [unrelated] := by
  exact ⟨rfl,rfl,rfl,rfl⟩

def file := SellerBar.facts h book [] "товар" "рубль" request .sarbash2016

/-- Контрпример к безусловному применению обычной проверки адресата.
Если вместо приобретателя проверять исходного кредитора, при том же заявлении
нельзя получить совместимый с § 6 результат ни на одной книге с теми же записями. -/
theorem wrongRecipient :
    ∃ o, Consistency.Composition.Witness (AssignedBar.model String Unit) file o ∧
      o.ledger.applied request.notice.id = 300 ∧
      ∀ b : Discharge.Book String String, b.records = request.other.records →
        ¬ Consistency.Composition.Witness (SetoffPostingConsistency.model String)
          (AssignedPosting.ordinary file b) (AssignedBar.projection b book.through o) := by
  have ok := results.1
  unfold trial at ok
  cases e : SellerSetoff.run h book [] [] src "товар" "рубль" (query 2) 12 request .sarbash2016 with
  | none => rw [e] at ok; contradiction
  | some pair =>
    obtain ⟨u,o⟩ := pair
    rw [e] at ok
    have amt : o.applied = 300 := congrArg (fun z => z.2.2.2.1) (Option.some.inj ok)
    have joint := (SellerBar.joint ..).mp e
    have posted : AssignedBar.produced file o := ((SellerSetoff.accepted ..).mp e).2.2
    have id : o.notice = request.notice :=
      (AssignedSetoff.assessed_on file.history.price request.other request.basis request.notice
        .sarbash2016 [] request.early o posted).choose_spec.choose_spec.2.2.1
    unfold AssignedSetoff.Result.applied at amt
    rw [id] at amt
    refine ⟨o,joint.2,amt,?_⟩
    intro b same regular
    have zero : o.ledger.applied request.notice.id = 0 :=
      (AssignedPosting.refused_iff file o b posted same rfl).mp regular
    omega

theorem noCommonOrdinary (b : Discharge.Book String String) (same : b.records = request.other.records) :
    ¬ AssignedPosting.Combined file b := by
  obtain ⟨o,special,_,never⟩ := wrongRecipient
  rintro ⟨x,assigned,ordinary⟩
  have eq := AssignedBar.unique file ⟨rfl,rfl⟩ x o assigned special
  subst x
  exact never b same ordinary

end Obligations.Audit.SellerSetoffTests
