import Audit.BookPauseCutsLoss
namespace Obligations.Audit.BookPauseCuts
open IndependentGuarantee IndependentGuarantee.GuaranteeResponse
open BookReviewCuts
open Surety (Moment)
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option quotPrecheck false

variable {K P : Type} [DecidableEq K] [DecidableEq P]

def checked (f : Variation.File K P) (p : Proceedings K P) (t : Moment) := do
  let s ← suspensionAt f p t
  let tasks ← holdNotices f p t
  return (s,tasks)

theorem checkedExact (f : Variation.File K P) (p : Proceedings K P) (t : Moment)
    (s : Option (Suspension K)) (tasks : List (Service K P)) :
    checked f p t = .ok (s,tasks) ↔
    suspensionAt f p t = .ok s ∧ holdNotices f p t = .ok tasks := by
  cases a : suspensionAt f p t <;> cases b : holdNotices f p t <;>
    simp [checked,a,b,bind,Except.bind,pure,Except.pure]

def duty (who : Nat) (start : Moment) : Service Nat Nat :=
  ⟨⟨2,who,.perform (.holdReasonsAndTerm 17)⟩,start,none,none,none⟩

theorem early :
    holdNotices normal tooEarly now =
      .ok [duty 3 ⟨30,6⟩,duty 1 ⟨30,6⟩] ∧
    suspensionAt normal tooEarly now = .error .beforeReceipt ∧
    checked normal tooEarly now = .error .beforeReceipt ∧
    result normal tooEarly now = .error .beforeReceipt := ⟨rfl,rfl,rfl,rfl⟩

def state : Suspension Nat := ⟨pause now (some true) 7,.justified,true,stop,stop⟩

theorem duties :
    checked normal hold now = .ok (some state,[duty 3 now,duty 1 now]) :=
  (checkedExact ..).mpr ⟨rfl,rfl⟩

def answer (who day : Nat) : Proceedings Nat Nat :=
  {guarantee := 100,demand := 17,
   messages := [⟨100,17,2,who,now,⟨day,1⟩,.refusal [.statutory .expired]⟩]}

def served (day : Nat) : Service Nat Nat :=
  ⟨⟨2,3,.perform (.refusalReasons 17)⟩,now,some ⟨day,1⟩,some ⟨day,1⟩,some 37⟩

theorem delivery :
    notices late (answer 3 37) later = .ok [served 37] ∧
    notices late (answer 3 38) later = .ok [served 38] ∧
    notices late (answer 0 37) later =
      .ok [⟨⟨2,3,.perform (.refusalReasons 17)⟩,now,none,none,some 37⟩] ∧
    result late hold now = .ok (some (.refuse [.expired])) :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem byDeadline (day : Nat) : (served day).timeliness later = .timely ↔ day ≤ 37 := by
  rw [BookPause.notice_deadline (served day) 37 later rfl rfl]
  simp [served,later,Variation.byTime,Surety.Moment.before]
  omega

end Obligations.Audit.BookPauseCuts
