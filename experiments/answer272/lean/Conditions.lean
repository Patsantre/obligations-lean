import Relation
namespace Ledger
set_option autoImplicit false

def on (n : Nat) := n == 1
def off (n : Nat) := n == 0
def put (p : Bool) (n : Nat) := if p then n else 0
def due (p : Bool) (n : Nat) : Field := least n (put p n)
def zero : Field := mark 0
def unit : Field := mark 1
def positive (i : Nat) : Field := tie i (fun n => .state (0 < n))
def either (a b : Bool) := a || b
def atMost (x y : Nat) := decide (x ≤ y)
def before (x y : Nat) := decide (x < y)
def between (lo n hi : Nat) := decide (lo ≤ n ∧ n ≤ hi)
def live (c : Time) (day : Nat) := atMost day c.cut
def visible (c : Time) (day : Nat) := atMost day c.seen
def reached (c : Time) (day : Nat) := live c day && visible c day
def first (c : Time) (d j : Nat) := c.cut > d || (c.cut == d && c.tick ≥ j)
def learned (c : Time) (d j : Nat) := c.seen > d || (c.seen == d && c.instant ≥ j)
def residual (c i : Nat) := balance c i
def pay (i cost : Nat) := tie i fun x => .rest x cost
def usedUp (i limit : Nat) := tie i fun x => .bound x limit
def diff (i j : Nat) : Field := fun p => .rest (p.getD i 0) (p.getD j 0)
def sumLeft (a i j : Nat) : Field := fun p => .rest a (p.getD i 0 + p.getD j 0)
def triggered (i gross : Nat) := tie i fun x => .bound gross (x*gross)

abbrev Filter := Nat × Row
def masked (checks : List Filter) (r : Row) :=
  checks.any (fun t => (r.get? t.1).any t.2.contains)
def restrict (fs : List Filter) (q : Ask) : Ask := fun r => if masked fs r then .unknown else q r
def unavailable (fs : List Filter) (q : Ask) : Ask := fun r => if masked fs r then .inapplicable else q r

/-- Допуск относится к языку испытания, дальнейшие проверки лежат
в соответствующем предмете доказывания. -/
def profile (axes : List Row) (judge : Time → Row → Gate) : Guard := fun facts =>
  match signature axes facts with
  | some e => halt e
  | none =>
    match facts with
    | 1::d::h::k::i::m::rest => judge ⟨d,h,k,i,m⟩ rest
    | _ => halt .shape

/-- Одну количественную ось можно заменить интервалом, сохранив
проверку всех остальных координат и формы запроса. -/
def withRange (ok : Nat → Bool) : Nat → Sheet → Facts → Bool
  | 0, _::as, v::vs => ok v && grid as vs
  | i+1,a::as,v::vs => a.contains v && withRange ok i as vs
  | _,_,_ => false

def wider (axes : Sheet) (i : Nat) (ok : Nat → Bool)
    (judge : Time → Row → Gate) : Guard := fun facts =>
  match facts with
  | 1::d::h::k::j::m::rest =>
    if withRange ok i axes facts then judge ⟨d,h,k,j,m⟩ rest else profile axes judge facts
  | _ => halt .shape

def choiceRepair (action : Nat) : Menu :=
  let price := put (action == 1) 15
  let invoice := put (action == 3) 22
  rule [mark action,least 22 (price + invoice),holds (action == 2 || action == 4)]
def located (defaultAt overrideAt attempt : Nat) : Menu :=
  let actual := if off overrideAt then defaultAt else overrideAt
  rule [mark actual,tie 0 (fun site => .state (site == attempt)),balance 1 1]

def tenderCurrency (status medium amount : Nat) : Menu :=
  let liveDebt := status == 1
  rule [mark status,due liveDebt medium,due liveDebt amount,due liveDebt 10,due liveDebt 20]
def allocate (established firstBeforeSecond : Bool) (paid : Nat) : Menu :=
  let funds := put established paid
  let a := put established 60
  let b := put established 40
  let firstShare := if firstBeforeSecond then least funds a else left funds b
  rule [holds established,firstShare,balance funds 1,balance a 1,balance b 2]

/-- Остатки по двум должникам и двум кредиторам. Верхняя левая графа
пробегает весь допустимый целый интервал от max(x,y)-x до 2-x.
Эквивалентное перечисление берётся по выплаченному и оставшемуся вместе. -/
def matrixRow (x y opening : Nat) : Pattern :=
  [left opening x,left 3 opening,left 2 opening,left opening y,left 5 (x+y)]
def matrices (x y : Nat) : Menu :=
  let m := max x y
  ⟨matrixRow x y m, ((List.range (2-m)).map fun j => matrixRow x y (m+1+j))⟩
def lodge (entitled : Bool) : Menu :=
  rule [holds entitled,triggered 0 100,balance 100 1]

def noticeView (whenDue cut event certificate : Nat) : View :=
  let concluded := between 15 whenDue (cut-2) && atMost 2 cut
  let withoutEvent := readOne (bit concluded)
  let withEvent := readOne 0
  if event == certificate then
    if decide (withoutEvent = withEvent) then withEvent else .unknown
  else if on event then withEvent else withoutEvent

def awardOptions (cap : Nat) (floorRule : Bool) : Menu :=
  let choice := fun n => [unit,mark n,zero]
  if cap ≤ 1 then rule [unit,due floorRule cap,holds (!floorRule)]
  else ⟨choice 1,(List.range (cap-2)).map (fun i => choice (2+i))⟩

def exposure (cause cap : Nat) : Menu :=
  rule [holds (off cause),triggered 0 cap,mark cause]

def offsets (a b credit : Nat) : Menu :=
  let keep := a+b-credit
  let lo := a-credit
  let hi := min a keep
  let line := fun x => [mark x,balance keep 0,sumLeft (a+b) 0 1]
  ⟨line lo,(List.range (hi-lo)).map fun i => line (lo+1+i)⟩


/-- Баланс двух требований. Наличный объём и лимит заявления независимы.
Запись зачёта одна, её стороны отражаются двумя связанными проводками. -/
def settlement (proper permitted canUse : Bool) (paid tranche cap availableClaim : Nat) : Menu :=
  let amount := put permitted tranche
  let maximum := put canUse (min cap availableClaim)
  rule [holds proper,least (100-paid) amount,usedUp 1 maximum,
        balance (100-paid) 1,diff 1 2,balance availableClaim 2,total 3 4,
        positive 2,tie 7 (fun x => .recorded (2*x))]

def portions (cash consent paid clause ban divisible burden title : Nat) (q : Ask) : Gate :=
  let size := 100-paid
  let request := if on clause then 30 else size
  let divides := before request size
  let need := divides && off cash && off ban
  let testHard := need && divisible == 2 && off consent
  let titleQuestion := testHard && burden == 2
  let gap := put (need && off divisible) 2 + put (testHard && off burden) 3 +
    put (titleQuestion && off title) 4
  let blocked := (divides && on ban) || (need && on divisible) ||
    (titleQuestion && on title)
  let pass := !blocked && off gap && size > 0
  let known := off gap
  let who := if pass then 6 else 3
  let bound := if pass then request else size
  let conditions := [mark (gap + bit pass),due known who,least (put known size) bound,
    balance (put known size) 2,mark paid]
  openCase (rule conditions) q blocked


/-- Даты задают допустимость зачёта. Проверка наличия долга на дату
ведомости остаётся самостоятельной даже при недоступности зачёта. -/
def transferBook (t : Time) (basis opens dueDay notice declaration : Nat) (q : Ask) : Gate :=
  let sound := atMost basis opens && (off dueDay || atMost opens dueDay) &&
     before 6 notice && atMost notice declaration
  let availableOnDelivery := atMost opens notice
  let payable := off dueDay || atMost dueDay declaration
  let historic := before basis notice || (basis == notice && t.mode != 0)
  let timely := t.mode == 2 || (availableOnDelivery && (off dueDay || before dueDay notice))
  let usable := historic && timely && atMost opens declaration && payable
  let balanceN := put (live t opens) 50
  if !sound then halt .impossible
  else if !live t declaration || !visible t t.cut then halt .time
  else openCase (settlement true true usable 10 60 40 balanceN) q

inductive Role where
  | customer | builder | fund
  deriving DecidableEq, BEq

def parties (form fund : Nat) : List Role :=
  let joined := if on fund then [Role.fund] else []
  if on form then .customer :: .builder :: joined
  else [.builder,.customer] ++ joined

def consolidation (t : Time) (form fund registration : Nat) (q : Ask) : Gate :=
  let members := parties form fund
  let gap := live t 12 && (!visible t 15 || registration == 2)
  let merges := fun r => live t 12 && !gap && on registration &&
                         members.contains .customer && members.contains r
  let old := merges .builder
  let acquired := merges .fund
  let settled := put old (120000-20000-75000) + put acquired 75000
  let count := bit (!old) + bit (!acquired)
  let doc := rule [holds gap,mark settled,balance (put (!gap) (120000-20000)) 1,due (!gap) count]
  if t.cut < 10 || t.cut > 40 then halt .outside
  else if !visible t t.cut then halt .time else openCase doc q

end Ledger
