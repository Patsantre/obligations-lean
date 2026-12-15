import Audit.BookDispatchUncertain
namespace Obligations.Audit.BookDispatch
open IndependentGuarantee IndependentGuarantee.Commencement
open Surety (Moment)
variable {K P : Type}

def journal (t : Nat) (a : Action String) : History String String :=
  {entries := [⟨"г","банк","фонд",⟨14,t⟩,a,true⟩],completeThrough := some (.endOfDay 14)}

def opened (t u : Nat) (a : Action String) (start : Start String) :=
  let c : Case String String := {sentOn := none,issueHistory := some (journal t a)}
  let g := BookPromise.promise
  c.opening {g with validity := {g.validity with start := start}} (.atMoment ⟨14,u⟩)

def eventAt (t : Nat) := Stamp.exact ⟨14,t⟩
def atRelease (t : Nat) : Opening := ⟨.recorded (eventAt t),eventAt t⟩

theorem same_day :
    opened 2 1 .dispatched .dispatch = .ok none ∧
    opened 2 2 .dispatched .dispatch = .ok (some (atRelease 2)) ∧
    opened 2 3 .handedOver .dispatch = .ok (some (atRelease 2)) ∧
    opened 2 3 .prepared .dispatch = .ok none ∧
    opened 2 3 .dispatched .receipt = .ok none ∧
    opened 2 3 .handedOver .receipt = .ok (some (atRelease 2)) ∧
    opened 2 3 .dispatched (.dated 15) = .ok none := by
  repeat' first | apply And.intro | rfl

theorem two_clocks (d : Nat) :
    (Stamp.mk d none).reached (.undatedOrder d) = .ok true ∧
    strict ⟨d,none⟩ ⟨d,none⟩ = .error .orderUnknown ∧
    le (orderAt ⟨d,none⟩ 0) (orderAt ⟨d,none⟩ 1) ∧
    ¬ le (orderAt ⟨d,none⟩ 1) (orderAt ⟨d,none⟩ 0) := by
  simp [strict,Stamp.reached,When.day,le,orderAt]

end Obligations.Audit.BookDispatch
