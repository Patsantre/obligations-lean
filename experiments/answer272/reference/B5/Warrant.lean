import B5Projection
import B5Survivor
import Audit.Trial272.Succession
import Audit.Trial272.Earnest
import Audit.Trial272.Future
import Audit.Trial272.Takeover
import Audit.Trial272.Charge

/-!
Проверка значений, скрытых или ошибочно предъявленных как ответ.
Поля и суммы уже получены в A и B. Их повторное чтение не меняет ни
условия допуска, ни сами программы. Флаг разрешения не есть сумма.
-/
namespace B5.Warrant
open Obligations.Audit Trial272 Scope
set_option maxRecDepth 32768
set_option maxHeartbeats 26000000

def before : Nat → List Rule
  | 155 => [(0,[3,4],[1,2])]
  | 182 => [(0,[2,4],[1,2,3]),(3,[0],[3])]
  | 196 => []
  | 219 => [(0,[2],[1,2])]
  | _ => []

def revised : Nat → List Rule
  | 155 => (2,[4],[2]) :: before 155
  | 196 => [(1,[5],[1])]
  | 219 => []
  | n => before n

/-- Отдельный вопрос о стоимости уже возникших имущественных прав
даёт нулевой вклад до возникновения. Установление титула здесь не требуется. -/
def stock : Nat → List Rule
  | 182 => [(0,[2],[1,2,3]),(0,[4],[1,3]),(3,[0],[3])]
  | n => revised n

def field (n : Nat) := if n == 196 then 1 else 2
def evaluate (n : Nat) (rules : Nat → List Rule) (a b : Outcomes) :=
  if a.isEmpty || b.isEmpty then 0
  else common ((a ++ b).map fun x => showAt (rules n) [] x (field n))

theorem exact (n : Nat) (rules : Nat → List Rule) (a b : Outcomes) (x : Nat) :
    evaluate n rules a b = x + 1 ↔
    a ≠ [] ∧ b ≠ [] ∧ ∀ y ∈ a ++ b, showAt (rules n) [] y (field n) = x+1 := by
  let see := fun y => showAt (rules n) [] y (field n)
  have criterion (s : Outcomes) (ne : s ≠ []) :
      common (s.map see) = x+1 ↔ ∀ y ∈ s, see y = x+1 := by
    rw [common_iff]
    constructor
    · intro h z hz; exact h.2 _ (List.mem_map.mpr ⟨z,hz,rfl⟩)
    · intro h
      refine ⟨?_,?_⟩
      · cases s <;> simp_all
      · intro v hv
        obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hv
        exact h z hz
  cases a with
  | nil => simp [evaluate,List.isEmpty]
  | cons y ys =>
    cases b with
    | nil => simp [evaluate,List.isEmpty]
    | cons z zs =>
      have eq := criterion ((y::ys) ++ (z::zs)) (by simp)
      change common (List.map see ((y::ys) ++ (z::zs))) = x+1 ↔ _
      rw [eq]
      simp [see]

theorem distinguishesGap :
    evaluate 196 before [[3,5]] [[3,5]] = 6 ∧
    evaluate 196 revised [[3,5]] [[3,5]] = 0 ∧
    evaluate 196 revised [[1,4]] [[1,4]] = 5 ∧
    evaluate 155 before [[2,2,4]] [[2,2,4]] = 5 ∧
    evaluate 155 revised [[2,2,4]] [[2,2,4]] = 0 :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

def bank (p due paid : Nat) := Charge.P219.actual
  (hearing Charge.P219.docketKey [1,p,due,paid] 4 4 0)
def net (due paid : Nat) :=
  evaluate 219 revised (bank 0 due paid) (bank 1 due paid)

theorem matureUnpaid :
    bank 2 3 0 = [[2,200,200],[2,201,201]] ∧
    bank 0 3 0 = [[0,200,200]] ∧ bank 1 3 0 = [[1,201,201]] ∧
    net 3 0 = 0 := ⟨rfl,rfl,rfl,rfl⟩

theorem paidEarly :
    bank 2 3 100 = [[2,200,100]] ∧
    bank 0 3 100 = [[0,200,100]] ∧ bank 1 3 100 = [[1,200,100]] ∧
    net 3 100 = 101 ∧ evaluate 219 before (bank 2 3 100) (bank 2 3 100) = 0 :=
    ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem onAssessment :
    bank 2 4 0 = [[2,200,200]] ∧ net 4 0 = 201 ∧ net 4 100 = 101 :=
    ⟨rfl,rfl,rfl⟩

/-- При прежнем дне созревания 3 и номинале 100
    каждый полный платёж процентов снимает различие в контрольной записи.
    Для неполного платежа произвольного размера до 100 формула B
    требует отдельной проверки округления. -/
theorem paidAfter (k p : Nat) (h : 100 ≤ p) :
    Charge.P219.separate (hearing Charge.P219.docketKey [1,2,k,p] 4 4 0) =
    [[2,200,200-p]] := by
  simp [Charge.P219.separate, hearing, h, one, show max 1 2 = 2 by decide]

theorem beforeOrigin (a b f t : Nat) :
    Future.P182.separate (hearing Future.P182.docketKey [a,b,f] 6 t 0) =
    [[4,0,0,0]] := rfl

theorem notAnAsset :
    evaluate 182 revised [[4,0,0,0]] [[4,0,0,0]] = 0 ∧
    evaluate 182 stock [[4,0,0,0]] [[4,0,0,0]] = 1 ∧
    evaluate 182 stock [[2,0,0,0]] [[2,0,0,0]] = 0 := ⟨rfl,rfl,rfl⟩

def run (n : Nat) (p : Trial) (facts : Vector) (c k : Nat) : Outcomes :=
  let ev := hearing p.key facts c k 0
  let a := p.applyRules ev
  let b := p.independent ev
  [[a.length,b.length],
   [evaluate n before a b,evaluate n revised a b,evaluate n stock a b],
   flags n p (1::c::0::k::0::0::facts) a,flags n p (1::c::0::k::0::0::facts) b] ++ a ++ b


section Fraction
open Obligations Damages Damages.DefaultInterest Trial272.Interest
/-- Проверяем обе полные версии предпринимательского статуса.
1 в ответе означает сумму, 2 необходимость уточнить округление,
3 иную ошибку. Ноль суммы кодируется отдельно. -/
def bothVersions (yes roundUp : Bool) (p : Nat) : Vector :=
  let a := ledger (debt 0) 3
  let profile := if roundUp then { a with rounding := .agreedHalfUp } else a
  let f := report 0 0 0
  let doc := {f with receipts := [⟨f.ref,10,9,atDay 3,atDay 3,.paidInterest395,p⟩]}
  let yesAt := ClaimTransfer.Statutory.Evidence.decided true (atDay 3)
  let biz := ClaimTransfer.Statutory.Evidence.decided yes (atDay 3)
  let t : CompoundTerms Nat Nat := ⟨a.ref,.agreement 12 biz,yesAt,fun day => day == 3,fun _ => .liable⟩
  match profile.price doc {compound := some t} (atDay 4) (atDay 4) with
  | .ok v => [1,v.awarded,v.awarded-p]
  | .error .rounding => [2]
  | _ => [3]

def coins (p : Nat) : Outcomes :=
  [bothVersions false false p,bothVersions true false p,
   bothVersions false true p,bothVersions true true p]

theorem halfUnit :
    coins 50 = [[1,200,150],[2],[1,200,150],[1,201,151]] ∧
    coins 51 = [[1,200,149],[2],[1,200,149],[1,200,149]] :=
  ⟨rfl,rfl⟩

theorem forgetsPaid (p : Nat) (h : 0 < p) (less : p < 100) :
    let ev := hearing Charge.P219.docketKey [1,2,3,p] 4 4 0
    Charge.P219.separate ev = [[2,200,200-p],[2,201,201]] ∧
    Charge.P219.balance ev [2,201,201] = false := by
  have g : ¬ p ≥ 100 := by omega
  have e : 201+p ≠ 201 := by omega
  simp [Charge.P219.separate,Charge.P219.balance,hearing,g,one,e,show max 1 2 = 2 by decide]

/-- Независимая арифметика учебного примера. С дня 3 созрели 100,
за вычетом фактического платежа. Договорное округление выделено. -/
theorem fractional (p : Nat) (somePaid : 0 < p) (part : p < 100) :
    (100 - p) % 100 ≠ 0 ∧
    (2*(100-p)+100)/200 = (if p ≤ 50 then 1 else 0) := by
  have h : (100-p)%100 = 100-p := Nat.mod_eq_of_lt (by omega)
  rw [h]
  split <;> omega
end Fraction


/-- К 20-му известны пороки из документа 18-го, но заключение,
помеченное 22-м, ещё не поступило. При таком срезе проверяем обе
возможные оценки и отсутствие оговорки. Значение 0 означает пробел,
1 отсутствие передачи цены, 2 передачу. Профиль ограничен двумя частями. -/
def price (bad cut : Nat) (e : Option Bool) : Nat :=
  let terms := match bad with | 1 => ["работы"] | 2 => ["цена"] | 3 => ["цена","работы"] | _ => []
  match BookPackage.flags terms e cut 22 with
  | .ok r => 1 + bit r.1
  | _ => 0

def priceChoices (bad cut : Nat) := [none,some false,some true].map (price bad cut)
def allPrices (bad cut : Nat) := common (priceChoices bad cut)

theorem allAssessments (d k : Nat) (h : d = 10 ∨ d = 20) (s : k = 2 ∨ k = 3)
    (e : Option Bool) : price k d e = 1 := by
  rcases h with hd | hd <;> subst d <;> rcases s with hk | hk <;> subst k <;> cases e with
  | none => rfl
  | some x => cases x <;> rfl

theorem whenAssessmentMatters :
    priceChoices 1 10 = [1,1,2] ∧ priceChoices 1 20 = [1,1,2] ∧
    allPrices 1 20 = 0 ∧ allPrices 3 20 = 1 := ⟨rfl,rfl,rfl,rfl⟩

def contract (cut bad : Nat) : Outcomes :=
  let p := Succession.P203.trial
  let ev := hearing p.key [bad,1] cut 20 0
  [p.applyRules ev |>.headD [],p.independent ev |>.headD [],priceChoices bad cut,[allPrices bad cut],
   [ (p.applyRules ev).length, (p.independent ev).length]]

def probe : Vector → Outcomes
  | [203,c,bad] => contract c bad
  | [0,p] => coins p
  | 155::c::k::fs => run 155 Earnest.P155.trial fs c k
  | 182::c::k::fs => run 182 Future.P182.trial fs c k
  | 196::c::k::fs => run 196 Takeover.P196.trial fs c k
  | 219::c::k::fs => run 219 Charge.P219.trial fs c k
  | _ => []

end B5.Warrant
