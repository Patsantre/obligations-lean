import Audit.Trial272.Replace

/-!
Две записи об ущербе в одном деле. Номер строки нужен для адресации.
Событие и объект здесь обозначают установленные хозяйственные факты, а
не номера заявлений. Координата доли отсчитывается в единицах суммы
внутри одной потери за один неделимый период. Для пересекающихся
периодов без такой разбивки вывод о точной сумме откладывается.
-/
namespace Obligations.Audit.JointFive.Loss

structure Scope where
  claim : Nat
  debtor : Nat
  creditor : Nat
  currency : Nat
  deriving DecidableEq, Repr

structure Trace where
  event : Option Nat
  asset : Option Nat
  period : Option (Nat × Nat)
  start : Option Nat
  deriving DecidableEq, Repr

structure Item where
  file : Scope
  row : Nat
  trace : Trace
  amount : Nat
  deriving DecidableEq, Repr

inductive Missing where
  | event
  | asset
  | period
  | allocation
  | portion
  deriving DecidableEq, Repr

inductive Decision where
  | wrongClaim
  | repeatedNumber
  | invalidPeriod
  | clear (overlap : Nat)
  | alternatives (need : List Missing) (ifSame : Nat)
  | pending (need : List Missing)
  deriving DecidableEq, Repr

def unknown (x y : Option α) := x.isNone || y.isNone

def separated (x y : Option Nat) :=
  match x,y with
  | some a, some b => a != b
  | _,_ => false

def invalid (d : Option (Nat × Nat)) := d.any fun o => decide (o.2 ≤ o.1)

def periodsApart (x y : Option (Nat × Nat)) :=
  match x,y with
  | some a, some b => a.2 ≤ b.1 || b.2 ≤ a.1
  | _,_ => false

def independent (a b : Trace) :=
  separated a.event b.event || separated a.asset b.asset || periodsApart a.period b.period

def missing (a b : Trace) : List Missing :=
  (if unknown a.event b.event then [.event] else []) ++
  (if unknown a.asset b.asset then [.asset] else []) ++
  (if unknown a.period b.period then [.period] else
    if a.period != b.period then [.allocation] else []) ++
  (if unknown a.start b.start then [.portion] else [])

def intersection (i x j y : Nat) : Nat :=
  min (i+x) (j+y) - max i j

def identify (a b : Item) : Decision :=
  if a.file != b.file then .wrongClaim
  else if a.row == b.row then .repeatedNumber
  else if invalid a.trace.period || invalid b.trace.period then .invalidPeriod
  else if independent a.trace b.trace || a.amount == 0 || b.amount == 0 then .clear 0
  else
    let ask := missing a.trace b.trace
    if ask.contains .period || ask.contains .allocation || ask.contains .portion then .pending ask
    else
      let n := intersection (a.trace.start.getD 0) a.amount (b.trace.start.getD 0) b.amount
      if ask.isEmpty || n == 0 then .clear n else .alternatives ask n

def totals (a b : Item) : List Nat :=
  let sum := a.amount + b.amount
  match identify a b with
  | .clear n => [sum-n]
  | .alternatives _ n => [sum-n,sum]
  | _ => []

def questions : Decision → List Missing
  | .alternatives ask _ | .pending ask => ask
  | _ => []

def status : Decision → Nat
  | .clear _ => 0
  | .repeatedNumber => 1
  | .wrongClaim => 2
  | .invalidPeriod => 3
  | .alternatives _ _ => 4
  | .pending _ => 5

def flag : Missing → Nat
  | .event => 1
  | .asset => 2
  | .period => 3
  | .allocation => 4
  | .portion => 5

def priceDifference (qty unitCost : Nat) (cut known : Surety.Moment) : Option Nat :=
  let ending := CoverDamageExamples.endWork
  let result := Damages.Cover.difference ⟨ending.ref,.liable⟩ ending
    ⟨"секция","Тула","рубль",4,1000,.buy⟩
    (Trial272.Replace.prices qty unitCost 1400) (.deals false) cut known
  result.toOption.map (fun r => r.difference)

end Obligations.Audit.JointFive.Loss
