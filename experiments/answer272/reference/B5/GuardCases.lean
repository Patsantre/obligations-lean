import GuardTest
import WindowTest

/-! Три самостоятельные проверки результата. Они получают сведения дела
и предложенную ведомость. Никакой из проверяющих процедур не передаётся
ответ расчёта, с которым нужно согласиться. Области применения заданы
отдельно в опыте. -/
namespace B5.GuardCases
open Obligations Obligations.Audit Trial272 SubjectB.Dockets

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

/-- P144. На дату решения сохраняется либо вся сумма в ожидании,
либо весь неиспользованный остаток к платежу. Отказ исключает оба.
Проверка равенств по отдельным порядкам не заменяет проверку полноты. -/
def path (paid cut slot ord : Nat) : Record → Bool
  | [r,due,held] =>
    if slot < 5 then r == 3 && due + held == 0
    else if cut < 41 then r == 2 && due == 0 && held == 17
    else
      let received := if cut == 41 && ord != 0 then 0 else min paid 17
      held == 0 && due + received == 17 &&
        ((r == 0 && due == 0) || (r == 5 && due > 0))
  | _ => false

theorem pathFields (paid cut slot ord r x y : Nat) :
    path paid cut slot ord [r,x,y] = true ↔ [r,x,y] = schedule cut paid slot ord := by
  by_cases s : slot < 5
  · simp [path,schedule,s]
    <;> omega
  by_cases d : cut < 41
  · simp [path,schedule,s,d,and_assoc]
  by_cases e : 41 < cut
  · simp [path,schedule,s,d,e,show cut ≠ 41 by omega]
    split <;> omega
  have c : cut = 41 := by omega
  by_cases o : ord = 0
  · simp [path,schedule,s,c,o]
    split <;> omega
  · simp [path,schedule,s,c,o]
    omega

theorem pathIff (p c t k : Nat) (s : Record) :
    path p c t k s = true ↔ s = schedule c p t k := by
  rcases s with _|⟨r,_|⟨x,_|⟨y,_|⟨z,l⟩⟩⟩⟩
  · simp only [path,schedule]; repeat' split <;> simp
  · simp only [path,schedule]; repeat' split <;> simp
  · simp only [path,schedule]; repeat' split <;> simp
  · exact pathFields p c t k r x y
  · simp only [path,schedule]; repeat' split <;> simp

def cover (paid cut slot : Nat) (rs : Outcomes) :=
  let before := path paid cut slot 0
  let after := path paid cut slot 1
  rs.all (fun r => before r || after r) && rs.any before && rs.any after

theorem coverage (p c t : Nat) (rs : Outcomes) :
    cover p c t rs = true ↔ ∀ r, r ∈ rs ↔ r ∈ predicted p c t := by
  simp only [cover,Bool.and_eq_true,Bool.or_eq_true,List.any_eq_true,List.all_eq_true,pathIff,
    predicted,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro ⟨⟨only,⟨_,hp,rfl⟩⟩,⟨_,hq,rfl⟩⟩ r
    exact ⟨only r, fun u => by rcases u with rfl|rfl <;> assumption⟩
  · intro h
    exact ⟨⟨fun r => (h r).mp,_,(h _).mpr (Or.inl rfl),rfl⟩,_,(h _).mpr (Or.inr rfl),rfl⟩

theorem missingOrder (p : Nat) (h : 0 < p) :
    path p 41 5 1 [5,17,0] = true ∧ cover p 41 5 [[5,17,0]] = false := by
  simp [cover,path]
  omega

/-- P159. Удержание и требование возврата несовместимы. Остаток
подлежит возврату лишь после закрытия. Денежная квитанция дана на день 5. -/
def reserve (cut event cash : Nat) : Record → Bool
  | [held,due,back,used,closed] =>
    held + due + back + used == 10 &&
    (if event = 5 ∧ cut ≥ 3 then used == 8 else used == 0) &&
    back == (if cut < 5 then 0 else cash) &&
    (if cut < 4 ∧ used = 0 then closed == 0 && due == 0
     else closed == 1 && held == 0)
  | _ => false

theorem reserveExact (c e p h d b u k : Nat) :
    reserve c e p [h,d,b,u,k] = true ↔
      ((5 ≤ c → p + (if e = 5 then 8 else 0) ≤ 10) ∧ [h,d,b,u,k] = repay c e p) := by
  by_cases ev : e = 5
  · by_cases day : c < 3
    · simp [reserve,repay,ev,show bit true = 1 from rfl,show bit false = 0 from rfl,day,show ¬3 ≤ c by omega,show ¬4 ≤ c by omega,
        show ¬5 ≤ c by omega,show c < 4 by omega,show c < 5 by omega]
      split <;> omega
    by_cases endDay : c < 5
    · simp [reserve,repay,ev,show bit true = 1 from rfl,show bit false = 0 from rfl,show 3 ≤ c by omega,endDay,show ¬5 ≤ c by omega]
      <;> split <;> omega
    simp [reserve,repay,ev,show bit true = 1 from rfl,show bit false = 0 from rfl,show 3 ≤ c by omega,endDay,show 5 ≤ c by omega,show ¬c < 4 by omega]
    <;> omega
  · by_cases early : c < 4
    · simp [reserve,repay,ev,show bit true = 1 from rfl,show bit false = 0 from rfl,early,show ¬4 ≤ c by omega,show ¬5 ≤ c by omega,show c < 5 by omega]
      split <;> omega
    by_cases last : c < 5
    · simp [reserve,repay,ev,show bit true = 1 from rfl,show bit false = 0 from rfl,early,last,show 4 ≤ c by omega,show ¬5 ≤ c by omega]
      <;> omega
    simp [reserve,repay,ev,show bit true = 1 from rfl,show bit false = 0 from rfl,early,last,show 4 ≤ c by omega,show 5 ≤ c by omega]
    <;> omega

theorem beyond (x : Nat) (over : 2 < x) :
    (∀ a b c d k, reserve 5 5 x [a,b,c,d,k] ≠ true) ∧
    reserve 4 5 x [0,2,0,8,1] = true := by
  constructor
  · intro a b c d k h
    have v := (reserveExact _ _ _ _ _ _ _ _).mp h
    have w := v.1 (by decide)
    simp at w
    omega
  · rfl

/-- Из фактов получателя и ведомости другого дела. Для P144 разрешаем
как один, так и два исхода. В первой координате проверка по строкам,
во второй проверка полноты. -/
def evaluate : List Nat → Record
  | [137,clause,days,shut,a,b,c,d] =>
    let v := bit (WindowTest.precise clause days shut [a,b,c,d])
    [v,v]
  | [159,cut,event,cash,a,b,c,d,e] =>
    let v := bit (reserve cut event cash [a,b,c,d,e])
    [v,v]
  | 144::cut::paid::t::xs =>
    let rs := if xs.length == 6 then [xs.take 3,xs.drop 3] else [xs]
    [bit (rs.all (fun r => path paid cut t 0 r || path paid cut t 1 r)),
     bit (cover paid cut t rs)]
  | _ => []

theorem orderAndCoverage :
    evaluate [144,41,9,5,5,17,0] = [1,0] ∧
    evaluate [144,41,9,5,5,8,0,5,17,0] = [1,1] ∧
    evaluate [144,41,9,5,5,17,0,5,8,0] = [1,1] := by
  exact ⟨rfl,rfl,rfl⟩

end B5.GuardCases
