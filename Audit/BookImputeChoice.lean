import Audit.PaymentDirectionConsistency
namespace Obligations.Audit.BookImpute
open PaymentAllocation Consistency Composition

inductive Form where
  | written | oral | conduct

inductive Time where
  | before | during | prompt | late | unclear

inductive Notice where
  | absent
  | sent (form : Form) (side : Side) (perceived : Option Bool) (time : Time)

inductive Gap where
  | receipt | promptness | security | timing | conflictingRules
  deriving DecidableEq

def intent : Notice → Except Gap (Option Side)
  | .absent => .ok none
  | .sent _ _ _ .late | .sent _ _ (some false) _ => .ok none
  | .sent _ _ none _ => .error .receipt
  | .sent _ _ (some true) .unclear => .error .promptness
  | .sent _ s (some true) _ => .ok (some s)

inductive ExceptionRule where
  | usual | law (order : Order) | agreement (order : Order) | contested

structure Pair where
  notice : Notice
  special : ExceptionRule
  secured : Side → Option Bool
  timing : Option PairTiming

def dates (x y : Nat) : Order :=
  if x < y then .firstThen .first else if y < x then .firstThen .second else .proportional

def chronological : Option PairTiming → Except Gap Order
  | some (.dated x y) | some (.withoutDeadlines x y) => .ok (dates x y)
  | none => .error .timing

def ordinary (p : Pair) : Except Gap Order :=
  match p.secured .first,p.secured .second with
  | some false,some true => .ok (.firstThen .first)
  | some true,some false => .ok (.firstThen .second)
  | some _,some _ => chronological p.timing
  | _,_ => .error .security

def choose (p : Pair) : Except Gap Order := do
  match ← intent p.notice with
  | some s => return .only s
  | none =>
    match p.special with
    | .usual => ordinary p
    | .law o | .agreement o => return o
    | .contested => throw .conflictingRules

theorem priority (p : Pair) (s : Side) (f : Form) (t : Time)
    (timely : t = .before ∨ t = .during ∨ t = .prompt) :
    choose {p with notice := .sent f s (some true) t} = .ok (.only s) := by
  rcases timely with rfl|rfl|rfl <;> rfl

theorem ranked (p : Pair) (free : intent p.notice = .ok none) (usual : p.special = .usual) :
    choose p = ordinary p := by simp [choose,free,usual,bind,Except.bind]

theorem unsecured (p : Pair) (free : intent p.notice = .ok none) (usual : p.special = .usual)
    (a : p.secured .first = some false) (b : p.secured .second = some true) :
    choose p = .ok (.firstThen .first) := by
  rw [ranked p free usual]
  simp [ordinary,a,b]

theorem equal_security (p : Pair) (free : intent p.notice = .ok none) (usual : p.special = .usual)
    (x : Bool) (a : p.secured .first = some x) (b : p.secured .second = some x) :
    choose p = chronological p.timing := by
  rw [ranked p free usual]
  cases x <;> simp [ordinary,a,b]

end Obligations.Audit.BookImpute
