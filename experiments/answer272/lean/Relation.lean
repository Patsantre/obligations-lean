import Init

/-! Отношение между версиями фактов и документом.
Строка альтернативы содержит связанный набор позиций в фиксированном порядке.
Условия последующих граф могут обращаться к уже предъявленным значениям.
Условия приёма не строят образец документа. -/
namespace Ledger
set_option autoImplicit false

abbrev Row := List Nat
abbrev Sheet := List Row
def bit (b : Bool) : Nat := if b then 1 else 0

/-- Уравнения, проверяемые на одной графе. Неявное списание сверх
остатка запрещено. В rest применяется только доступная часть платежа. -/
inductive Term where
  | recorded (n : Nat)
  | state (b : Bool)
  | rest (claim tender : Nat)
  | bound (limit basis : Nat)
  | scale (numerator predecessor : Nat)
  | excess (left right : Nat)

def fitsTerm : Term → Nat → Bool
  | .recorded n, x => x == n
  | .state b, x => (x == 1 && b) || (x == 0 && !b)
  | .rest c p, x => x + min p c == c
  | .bound a b, x => decide (x ≤ a) && decide (x ≤ b) && (x == a || x == b)
  | .scale n k, x => decide (x * (k+1) ≤ n) && decide (n < (x+1) * (k+1))
  | .excess a b, x => b + x == max a b

abbrev Field := Row → Term
abbrev Pattern := List Field
def mark (n : Nat) : Field := fun _ => .recorded n
def holds (b : Bool) : Field := fun _ => .state b
def left (base paid : Nat) : Field := fun _ => .rest base paid
def least (m n : Nat) : Field := fun _ => .bound m n
def share (n denom : Nat) : Field := fun _ => .scale n (denom-1)
def over (n m : Nat) : Field := fun _ => .excess n m
def balance (base idx : Nat) : Field := fun prev => .rest base (prev.getD idx 0)
def total (i j : Nat) : Field := fun prev => .recorded (prev.getD i 0 + prev.getD j 0)
def tie (i : Nat) (f : Nat → Term) : Field := fun prev => f (prev.getD i 0)
def checkRow : Pattern → Row → Row → Bool
  | [],_,[] => true
  | f::fs,p,x::xs => fitsTerm (f p) x && checkRow fs (p ++ [x]) xs
  | _,_,_ => false
def fits (p : Pattern) (r : Row) : Bool := checkRow p [] r

/-- Одна версия может развернуться в несколько исходов.
Объединение сохраняет все листья, а не только один на версию. -/
structure Menu where
  first : Pattern
  rest : List Pattern := []
def rule (p : Pattern) : Menu := ⟨p,[]⟩
def Menu.all (m : Menu) := m.first :: m.rest
def join (m n : Menu) : Menu := ⟨m.first,m.rest ++ n.all⟩
def alternatives (x y : Pattern) : Menu := join (rule x) (rule y)
def refineFact (e : Nat) (f : Bool → Menu) :=
  if e == 2 then join (f false) (f true) else f (e == 1)
def branch (m : Menu) (r : Row) := m.all.any (fun p => fits p r)
def backed (m : Menu) (s : Sheet) := s.all (branch m)
def covers (m : Menu) (s : Sheet) := m.all.all (fun p => s.any (fits p))
def valid (m : Menu) (s : Sheet) := backed m s && covers m s

/-- Вопрос адресован всей строке. Неполная пара не образует ответ. -/
inductive Data where
  | single (x : Nat)
  | pair (x y : Nat)
  deriving Repr, DecidableEq
def Data.values : Data → Row
  | .single x => [x]
  | .pair x y => [x,y]
inductive View where
  | value (d : Data)
  | unknown
  | inapplicable
  | conflict
  | divided
  deriving DecidableEq, Repr
def View.values : View → Row
  | .value d => d.values
  | _ => []
def View.code : View → Nat
  | .value _ => 0
  | .unknown => 1
  | .inapplicable => 2
  | .conflict => 3
  | .divided => 4
abbrev Ask := Row → View
def readOne (x : Nat) : View := .value (.single x)
def inspectOne (i : Nat) : Ask := fun r =>
  match r.get? i with | some x => readOne x | _ => .unknown
def inspectTwo (i j : Nat) : Ask := fun r =>
  match r.get? i, r.get? j with | some x, some y => .value (.pair x y) | _,_ => .unknown
def common (q : Ask) : Sheet → View
  | [] => .unknown
  | r::rs => if rs.all (fun t => decide (q t = q r)) then q r else .divided

inductive Stop where
  | shape | outside | impossible | posting | detached | time | evidence | precision | unsupported
  deriving DecidableEq, Repr
def Stop.code : Stop → Nat
  | .shape => 10 | .outside => 11 | .impossible => 12 | .posting => 13
  | .detached => 14 | .time => 15 | .evidence => 16 | .precision => 17 | .unsupported => 18

/-- Узкий вывод из фактов при остановке хранится раздельно.
Признак содержательного отказа не означает дефекта документа. -/
inductive Gate where
  | stop (why : Stop) (independent : View)
  | ready (m : Menu) (q : Ask) (refusal : Bool)
def halt (r : Stop) := Gate.stop r .unknown
def openCase (m : Menu) (q : Ask) (refusal : Bool := false) := Gate.ready m q refusal
def accepts (g : Gate) (s : Sheet) : Bool :=
  match g with | .ready m _ _ => valid m s | _ => false
def answer (g : Gate) (s : Sheet) : Option View :=
  match g with
  | .stop .. => none
  | .ready m q _ => if valid m s then some (common q s) else none

def admissible (g : Gate) := match g with | .stop .. => false | .ready .. => true

/-- Для сравнения разрешена одна из пяти уже проверенных схем задания
вопроса или один из двух видов извлечения по индексам. -/
structure Time where
  cut : Nat
  tick : Nat
  seen : Nat
  instant : Nat
  mode : Nat
  deriving Repr
abbrev Facts := Row
abbrev Guard := Facts → Gate
def grid : List Row → Row → Bool
  | [], [] => true
  | a::as, v::vs => a.contains v && grid as vs
  | _,_ => false
def signature (axes : List Row) (v : Row) : Option Stop :=
  if axes.length != v.length || v.head? != some 1 then some .shape
  else if !grid axes v then some .outside
  else none
def status (g : Gate) (s : Sheet) : Nat :=
  match g with
  | .stop why _ => why.code
  | .ready m _ _ =>
    if s.isEmpty then 1
    else if backed m s then (if covers m s then 0 else 2)
    else if covers m s then 3 else 4

def repeats : Sheet → Bool
  | [] => false
  | x::xs => xs.contains x || repeats xs
def number (g : Gate) := match g with | .ready m _ _ => m.all.length | _ => 0

/-- Вход диагностической процедуры содержит только вектор и предложение.
Первые шесть показателей кодируют причину, допуск, класс U, мотив,
повтор и число листьев. Неразрешённая выдача имеет код 9. -/
def record (g : Gate) (s : Sheet) : Sheet :=
  let head := [status g s,bit (accepts g s),(answer g s).map View.code |>.getD 9,
    bit (match g with | .ready _ _ denied => denied | _ => false),bit (repeats s),number g]
  let u := ((answer g s).map View.values).getD []
  match g with
  | .stop _ uq => [head,u,[uq.code],uq.values]
  | .ready m _ _ => [head,u] ++ s.map (fun r => m.all.map (fun l => bit (fits l r)))
end Ledger
