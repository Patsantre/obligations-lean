import Catalog
import Correct

/-! Диагностика по каждому предъявленному значению до первого
нарушения в данной паре «строка, основание». Требования вычисляются
до использования очередного значения. Диагностика не входит в K. -/
namespace Ledger.Probe
set_option autoImplicit false

def parts : Term → Row
  | .recorded x => [1,x,0]
  | .state b => [2,bit b,0]
  | .rest x y => [3,x,y]
  | .bound x y => [4,x,y]
  | .scale x d => [5,x,d+1]
  | .excess x y => [6,x,y]

def inspect : Pattern → Row → Row → Sheet
  | [],_,[] => []
  | [],_,x::_ => [[0,x,7,0,0]]
  | _::_,_,[] => [[0,0,8,0,0]]
  | f::fs,p,x::xs =>
    let t := f p
    if fitsTerm t x then (1::x::parts t) :: inspect fs (p ++ [x]) xs
    else [0::x::parts t]

def clean (rows : Sheet) : Bool := rows.all fun r => r.head? == some 1

theorem correct (fs : Pattern) (p r : Row) :
    clean (inspect fs p r) = checkRow fs p r := by
  induction fs generalizing p r with
  | nil => cases r <;> rfl
  | cons f fs ih =>
    cases r with
    | nil => rfl
    | cons x xs =>
      cases h : fitsTerm (f p) x
      · simp only [inspect,h,Bool.false_eq_true,ite_false,checkRow,Bool.false_and]; rfl
      · simp only [inspect,h,ite_true,checkRow,Bool.true_and]
        exact ih _ _

theorem same_support (m : Menu) (s : Sheet) :
    (s.all (fun r => m.all.any (fun p => clean (inspect p [] r))) &&
    m.all.all (fun p => s.any (fun r => clean (inspect p [] r)))) = valid m s := by
  simp only [correct,valid,backed,covers]
  rfl

theorem width_parts (t : Term) : (parts t).length = 3 := by cases t <;> rfl

/-- Указанное место имеет верный префикс. Ширина подсказки сохраняется
даже при нарушении формы. -/
def Sequence : Sheet → Prop
  | [] => True
  | x::xs => x.length = 5 ∧ (x.head? = some 1 ∨ (x.head? = some 0 ∧ xs = [])) ∧ Sequence xs

theorem until_failure (fs : Pattern) (p r : Row) : Sequence (inspect fs p r) := by
  induction fs generalizing p r with
  | nil =>
    cases r
    · exact True.intro
    · exact ⟨rfl,Or.inr ⟨rfl,rfl⟩,True.intro⟩
  | cons f fs ih =>
    cases r with
    | nil => exact ⟨rfl,Or.inr ⟨rfl,rfl⟩,True.intro⟩
    | cons x xs =>
      cases h : fitsTerm (f p) x
      · simp only [inspect,h,Bool.false_eq_true,ite_false]
        exact ⟨by simp [width_parts],Or.inr ⟨rfl,rfl⟩,True.intro⟩
      · simp only [inspect,h,ite_true]
        exact ⟨by simp [width_parts],Or.inl rfl,ih _ _⟩

def report (g : Gate) (s : Sheet) : Sheet :=
  match g with
  | .stop why _ => [[why.code,0,0,0,0,0],[]]
  | .ready m _ _ =>
    [status g s,bit (valid m s),s.length,m.all.length,0,0] :: [] ::
      s.bind (fun r => m.all.map (fun p => (inspect p [] r).join))

def explain (k : Guard) : Sheet → Sheet
  | [] => report (halt .shape) []
  | v::s => report (k v) s

#print axioms parts
#print axioms inspect
#print axioms clean
#print axioms correct
#print axioms same_support
#print axioms width_parts
#print axioms Sequence
#print axioms until_failure
#print axioms report
#print axioms explain

end Ledger.Probe
