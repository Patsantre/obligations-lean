import Audit.BookPairCutsComplete
import Audit.BookDispatchTests
namespace Obligations.Audit.BookDispatchCuts
open IndependentGuarantee IndependentGuarantee.Variation IndependentGuarantee.Commencement
open BookPairCuts BookAutonomyCuts BookDispatch
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option quotPrecheck false

def dispatched (t : Nat) (act : Action Nat) : History Nat Nat :=
  {entries := [⟨100,2,0,⟨14,t⟩,act,true⟩],completeThrough := some (.endOfDay 15)}

def changed (t : Nat) (act : Action Nat) (start : Start Nat) : File Nat Nat :=
  let f := dossier false true false .withoutConsent
  {f with
    original := {f.original with validity := some {start := start,expiry := .dated 30}}
    givenToPrincipal := none
    caseData := {dataAt 8 with sentOn := none,issueHistory := some (dispatched t act)}
    events := [⟨stepTime,.assignment (proposal false)⟩]}


inductive Mode where | send | waitReceipt | hand | draft deriving DecidableEq

def source : Mode → Action Nat
  | .hand => .handedOver
  | .draft => .prepared
  | _ => .dispatched

def beginAt : Mode → Start Nat
  | .waitReceipt | .hand => .receipt
  | _ => .dispatch

inductive Point where | zero | one | two | three | four | five deriving DecidableEq

def ordinal : Point → Nat
  | .zero => 0
  | .one => 1
  | .two => 2
  | .three => 3
  | .four => 4
  | .five => 5

def inspect (f : File Nat Nat) : Row :=
  (collect f 0 1,collect f 0 3,collect f 3 4)

def casesAt (m : Mode) (t : Nat) := changed t (source m) (beginAt m)

inductive Pattern where | early | intervening | outOfOrder | silent deriving DecidableEq

def pattern (m : Mode) (t : Nat) :=
  if m == .draft || m == .waitReceipt then Pattern.silent
  else if t ≤ 1 then .early else if t ≤ 3 then .intervening
  else if t ≤ 4 then .outOfOrder else .silent

def due : Pattern → Row
  | .early => (paymentTo 3,.error .collision,paymentTo 3)
  | .intervening => (.ok none,.error .collision,paymentTo 3)
  | .outOfOrder => (.ok none,.ok none,.error .chronology)
  | .silent => (.ok none,.ok none,.ok none)

theorem compare (m : Mode) (p : Point) :
    inspect (casesAt m (ordinal p)) = due (pattern m (ordinal p)) := by
  cases m <;> cases p <;> rfl

theorem hidden :
    inspect (casesAt .send 5) = inspect (casesAt .draft 1) ∧
    (casesAt .send 5).stateAt ⟨15,3⟩ = .error .chronology := by
  refine ⟨?_,rfl⟩
  exact (BookDispatchCuts.compare .send .five).trans (BookDispatchCuts.compare .draft .one).symm

end Obligations.Audit.BookDispatchCuts
