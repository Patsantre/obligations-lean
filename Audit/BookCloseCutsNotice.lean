import Audit.BookCloseCutsTrace
namespace Obligations.Audit.BookCloseCuts
open IndependentGuarantee IndependentGuarantee.Variation IndependentGuarantee.Termination
open BookPauseCuts BookReviewCuts

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option quotPrecheck false


def servedAt (recipient : Nat) :=
  (inspect normal now).bind fun r =>
    r.notice [⟨100,2,some .expired,⟨31,1⟩,none⟩]
      [⟨100,2,recipient,⟨31,1⟩,some ⟨31,2⟩,true,none⟩] (some ⟨31,2⟩)

def timing {K P : Type} : Service K P → Option Examination.Promptness
  | .due _ _ _ u => some u
  | _ => none

theorem recipient :
    servedAt 1 = .ok (.due ⟨2,1,.perform (.termination 100)⟩ ⟨31,1⟩ (some ⟨31,2⟩) .timely) ∧
    servedAt 3 = .ok (.due ⟨2,1,.perform (.termination 100)⟩ ⟨31,1⟩ none .late) :=
  ⟨rfl,rfl⟩

theorem comparison :
    (servedAt 1).map timing =
      (BookRelease.response [BookRelease.knowledge] [BookRelease.message "наследник" true]).map timing ∧
    (servedAt 3).map timing =
      (BookRelease.response [BookRelease.knowledge] [BookRelease.message "фонд" true]).map timing := by
  rw [recipient.1,recipient.2,BookRelease.knowledge_test.2.2.2,BookRelease.knowledge_test.2.1]
  exact ⟨rfl,rfl⟩

def snapshot :=
  (inspect normal now).map fun r =>
    (r.newDemands,r.first.map Fact.ground,r.documentBack,r.pending.length)

theorem document :
    snapshot = BookRelease.state false [] 21 ∧
    snapshot ≠ BookRelease.state false [BookRelease.offer,BookRelease.back .copyOnly] 16 ∧
    (snapshot.map Prod.fst) =
      (BookRelease.state false [BookRelease.offer,BookRelease.back .issuedInstrument] 16).map Prod.fst := by
  obtain ⟨_,a,b,_,_,c⟩ := BookRelease.return_test
  have here : snapshot = .ok (.closed,[.statutory .expired],false,0) := rfl
  rw [here,a,b,c]
  refine ⟨rfl,?_,rfl⟩
  intro eq
  cases eq

def candidates (r : Termination.Report Nat Nat) :=
  ∀ e, (∃ o, BookRelease.initial r.events e o) ↔ e = ended

theorem firstAfterPayment :
    ∃ r, inspect (paid 17) later = .ok r ∧ r.events.length = 2 ∧ candidates r := by
  let r := ((inspect (paid 17) later).toOption.get (by decide))
  refine ⟨r,rfl,rfl,?_⟩
  intro e
  have h : firstEvents r.events = [ended] := rfl
  rw [← BookRelease.possible,h]
  simp

end Obligations.Audit.BookCloseCuts
