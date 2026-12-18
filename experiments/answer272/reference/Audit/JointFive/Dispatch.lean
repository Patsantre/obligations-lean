import Audit.BookDispatchUncertain

/-!
Сравнение двух событий. Выяснение порядка требуется ровно при разных
доступных пределах. Никакая сумма сама по себе не считается выплатой.
-/
namespace Obligations.Audit.JointFive.Dispatch
open IndependentGuarantee.Commencement

inductive Evidence where
  | independent
  | simultaneous
  deriving DecidableEq

structure Call where
  sent : Stamp
  presented : Stamp
  evidence : Evidence := .independent
  deriving DecidableEq

def coincidence (s t : Stamp) : Bool :=
  s.day == t.day && match s.ordinal,t.ordinal with
    | some i, some j => i == j
    | _,_ => true

def comparison (s t : Stamp) := BookDispatch.strict s t

def orders (q : Call) : List Bool :=
  match q.evidence with
  | .simultaneous => if coincidence q.sent q.presented then [true] else []
  | .independent =>
    match comparison q.sent q.presented with
    | .ok b => [b]
    | .error _ => [false,true]

def amount (remaining : Nat) (started : Bool) : Nat :=
  if started then remaining else 0

def limits (q : Call) (remaining : Nat) : List Nat :=
  ((orders q).map (amount remaining)).eraseDups

def askOrder (q : Call) (remaining : Nat) := decide (1 < (limits q remaining).length)

def status (q : Call) : Nat :=
  match orders q with
  | [false] => 0
  | [true] => 1
  | [] => 3
  | _ => 2

/-- Выплата фиксируется только отдельным доказанным поступлением.
Здесь выводится предел до платежа и возможность его принятия в данном варианте. -/
def consistentReceipt (limit : Nat) (receipt : Option Nat) : Bool :=
  match receipt with
  | none => true
  | some n => decide (n ≤ limit)

end Obligations.Audit.JointFive.Dispatch
