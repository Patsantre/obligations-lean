import Decision
import GuardCases

/-! Три контрольных сюжета используют существующие предикаты строк Б.5.
Разбор входа здесь не принимает ведомости и не получает ID испытания. -/
namespace Whole
set_option autoImplicit false

def examination (clause days shut : Nat) : Rule :=
  ⟨[false],fun _ => B5.WindowTest.precise clause days shut,
    fun r => if r.head? == some 1 then r.get? 2 else none⟩

def suspension (c paid slot : Nat) : Rule :=
  ⟨[false,true],fun b => B5.GuardCases.path paid c slot (bit b),fun r => r.get? 1⟩

def deposit (c event cash : Nat) : Rule :=
  ⟨[false],fun _ => B5.GuardCases.reserve c event cash,fun r => r.get? 1⟩

def deposited (c event cash : Nat) : Prepared :=
  if c ≥ 5 && cash + (if event == 5 then 8 else 0) > 10 then .error .overpaid
  else .ok (deposit c event cash)

inductive Form where
  | examination | suspension | deposit | interest | transfer
  deriving DecidableEq, Repr

def charge (clause biz day paid : Nat) : Prepared :=
  if clause > 1 || biz > 2 then .error .unsupported
  else Interest.prepare ⟨clause == 1, if biz = 2 then none else some (biz == 1), day, paid⟩

def account (g o d service statement assessment knowledge : Nat) (reading : Reading) : Prepared :=
  Transfer.prepare ⟨g,o,d,service,statement,assessment,knowledge,reading⟩

/-- Только целые дни и нулевой момент внутри дня. В профиле уступки
последними двумя полями передаются дни вручения и заявления. -/
def prepare : Form → Row → Prepared
  | .examination,[1,20,0,20,0,0,clause,n,shut] =>
    if clause ≤ 1 && shut ≤ 1 then .ok (examination clause n shut) else .error .unsupported
  | .suspension,[1,c,0,42,0,0,p,t] =>
    if c ≤ 42 && (t == 4 || t == 5) then .ok (suspension c p t) else .error .unsupported
  | .deposit,[1,c,0,5,0,0,e,p] =>
    if 3 ≤ c && c ≤ 5 && (e == 5 || e == 6) then deposited c e p else .error .unsupported
  | .interest,[1,4,0,4,0,0,a,b,d,p] => charge a b d p
  | .transfer,[1,c,0,k,0,m,g,o,d,notice,claim] =>
    match m with
    | 0 => account g o d notice claim c k .author
    | 1 => account g o d notice claim c k .inclusive
    | 2 => account g o d notice claim c k .other
    | _ => .error .unsupported
  | _,_ => .error .unsupported

/-- Неподвижные даты этого дела из Timeline.days. -/
def fromFile (form : Form) (v : Row) : Row :=
  if form == .transfer then v ++ [10,20] else v

def screen (form : Form) (v : Row) (sheet : Sheet) :=
  trace (prepare form v) sheet

def screenOriginal (form : Form) (v : Row) (sheet : Sheet) :=
  screen form (fromFile form v) sheet

end Whole
