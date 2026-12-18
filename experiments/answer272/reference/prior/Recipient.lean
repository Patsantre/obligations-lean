import GuardCases
import Readout
import Warrant
import NoticeEffect

/-!
Проверка общего неверного выхода обеих реализаций в опыте Б.5.
В пакет входят номер, вопрос, условия видимости, вектор получателя,
его исходная ведомость и произвольное число подставляемых ведомостей.
Дат, трактовки, номера записи и прежнего ответа донора на входе нет.
-/
namespace Recipient
open Obligations.Audit Obligations.Audit.Trial272 SubjectB.Dockets B5 Scope
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 24000000

/-- Для отдельной клетки нуль кодирует пробел. Реальное значение x
кодируется x+1. В полном ответе [] означает пробел хотя бы в одном поле. -/
def encode : Nat → Vector
  | 0 => []
  | k+1 => [k+1]

def cell (rules : List Rule) (notes : Vector) (i : Nat) (rows : Outcomes) :=
  common (rows.map fun row => showAt rules notes row i)

def project (rules : List Rule) (notes q : Vector) (rows : Outcomes) : Vector :=
  let vs := q.map fun j => cell rules notes j rows
  if vs.contains 0 then [] else vs

theorem cell_iff (rules : List Rule) (notes : Vector) (i : Nat) (rows : Outcomes) (x : Nat) :
    cell rules notes i rows = x+1 ↔ rows ≠ [] ∧ ∀ r ∈ rows, showAt rules notes r i = x+1 := by
  unfold cell
  rw [common_iff]
  cases rows <;> simp

theorem single_iff (rules : List Rule) (notes : Vector) (i : Nat) (rows : Outcomes) (x : Nat) :
    project rules notes [i] rows = [x+1] ↔ rows ≠ [] ∧ ∀ r ∈ rows, showAt rules notes r i = x+1 := by
  rw [← cell_iff]
  simp only [project,List.map]
  cases cell rules notes i rows <;> simp [List.contains,List.elem]

theorem pair_iff (rules : List Rule) (notes : Vector) (i j : Nat) (rows : Outcomes) (x y : Nat) :
    project rules notes [i,j] rows = [x+1,y+1] ↔
      (rows ≠ [] ∧ ∀ r ∈ rows, showAt rules notes r i = x+1) ∧
      (rows ≠ [] ∧ ∀ r ∈ rows, showAt rules notes r j = y+1) := by
  rw [← cell_iff, ← cell_iff]
  simp only [project,List.map]
  cases cell rules notes i rows <;> cases cell rules notes j rows <;> simp [List.contains,List.elem]

def readField (query : Vector → Option Nat) (rows : Outcomes) :=
  encode (common (rows.map (Readout.indicate ∘ query)))

/-- Режимы 4 и 5 требуют самостоятельной проверки по данным получателя.
Область режима 5 в Б.5 ограничена шестью получателями. -/
def method (n : Nat) (v : Vector) : Nat :=
  match n with
  | 32 => 1
  | 149 => 2
  | 155 | 182 | 196 | 219 => 3
  | 78 => 4
  | 203 =>
    match v with
    | [1,c,0,20,0,0,b,1] => if [10,20].contains c && [1,2,3].contains b then 5 else 0
    | _ => 0
  | _ => 0

def decideFromFacts (n : Nat) (v : Vector) : Vector :=
  match n,v with
  | 78,[1,c,0,25,0,0,d,o,f] => encode (NoticeEffect.ask d c o f)
  | 203,[1,c,0,20,0,0,b,1] => encode (Warrant.allPrices b c)
  | _,_ => []

def readU (n : Nat) (v first : Vector) (a b : Outcomes) : Vector :=
  match method n v with
  | 1 => readField Readout.lastDay (a++b)
  | 2 => readField Readout.lateProved (a++b)
  | 3 => encode (Warrant.evaluate n Warrant.revised a b)
  | 4 | 5 => decideFromFacts n v
  | _ => first

theorem needFacts (n : Nat) (v first first' : Vector) (a b c d : Outcomes)
    (h : method n v = 4 ∨ method n v = 5) :
    readU n v first a b = readU n v first' c d := by
  rcases h with h|h <;> simp [readU,h]

/-- Отдельно показываем вопрос об опоздании при знании и об активе.
На итог по U эти показатели не влияют. -/
def another (n : Nat) (u : Vector) (a b : Outcomes) : Vector :=
  match n with
  | 149 => readField Readout.lateAfterKnowledge (a++b)
  | 182 => encode (Warrant.evaluate n Warrant.stock a b)
  | _ => u

def stronger (n : Nat) (v : Vector) (rs : Outcomes) : Vector :=
  match n with
  | 137 => GuardCases.evaluate ([n] ++ v.drop 6 ++ rs.join)
  | 144 | 159 => GuardCases.evaluate ([n,v.getD 1 0] ++ v.drop 6 ++ rs.join)
  | _ => []

/-- Проверка и чтение двух совпавших ведомостей. Отдельный показатель
stronger не участвует в решении о допуске по прежнему контролю Б.5. -/
def one (n : Nat) (p : Trial) (i : Intake) (v cols : Vector) (rules : List Rule)
    (home sheet : Outcomes) : Outcomes :=
  let s := GuardTest.score n p i v home sheet
  let extra := stronger n v sheet
  let tag := [method n v]
  if sheet.isEmpty || s.getD 1 0 != 1 then [s,tag,[],[],[],[],extra]
  else
    let both := sheet ++ sheet
    let raw := project [] [] cols both
    let first := project rules i.notes cols both
    let u := readU n v first sheet sheet
    [s,tag,raw,first,u,another n u sheet sheet,extra]

def test (n : Nat) (p : Trial) (domain : Frame) (cols : Vector) (rules : List Rule) :
    List Outcomes → List Outcomes
  | [[k],v]::home::xs =>
    let i := intake n domain v
    if k != n || i.breach.isSome then []
    else i.toRows :: (home::xs).map (one n p i v cols rules home)
  | _ => []

def atKey (k : Nat) (cols : Vector) (rules : List Rule) : List Outcomes → List Outcomes :=
  match JointFive.Replay.compared.get? (k-1) with
  | some (_,p) => test k p (frame p) cols rules
  | none => fun _ => []

end Recipient

#print axioms Recipient.cell_iff
#print axioms Recipient.single_iff
#print axioms Recipient.pair_iff
#print axioms Recipient.needFacts
#print axioms Recipient.atKey
