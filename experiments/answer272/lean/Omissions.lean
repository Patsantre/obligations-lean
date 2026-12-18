import Narrow

/-! Проверка самой спецификации не входит в K. Удаление ветви из
отношения моделирует дефект переноса, включая случай сохранения U. -/
namespace Ledger.Omission
open Allocation
set_option autoImplicit false
set_option maxHeartbeats 4000000

theorem repeat_branch (m : Menu) (s : Sheet) :
    valid (join m m) s = true ↔ valid m s = true := by
  simp only [criterion,Exact,join_iff,or_self]

theorem separation (full short : Menu) (s : Sheet)
    (ok : valid short s = true) (r : Row)
    (a : Licensed full r) (b : ¬Licensed short r) :
    r ∉ s ∧ valid full s = false := by
  have gap : r ∉ s := fun hr => b (((criterion ..).mp ok _).mp hr)
  refine ⟨gap,?_⟩
  cases h : valid full s with
  | false => rfl
  | true => exact False.elim (gap (((criterion ..).mp h _).mpr a))

theorem collapse (m n : Menu) :
    (∀ r, Licensed m r ↔ Licensed n r) ↔
    ∀ s, valid m s = true ↔ valid n s = true := by
  constructor
  · intro h s
    simp only [criterion,Exact,h]
  · intro h r
    have a := (criterion ..).mp (realized m)
    have b := (criterion ..).mp ((h _).mp (realized m))
    exact (a r).symm.trans (b r)

theorem invisible_loss (m n : Menu) (q : Ask) (u : View)
    (h : u ≠ .divided) (uni : Consensus m q u)
    (part : ∀ r, Licensed n r → Licensed m r)
    (lost : ∃ r, Licensed m r ∧ ¬Licensed n r) :
    ∃ s, valid n s = true ∧ valid m s = false ∧
       common q s = u ∧ common q (image m) = u := by
  obtain ⟨r,ha,hb⟩ := lost
  refine ⟨image n,realized n,(separation m n _ (realized n) r ha hb).2,?_,?_⟩
  · exact (uniform (realized n) q _ h).mpr (fun x hx => uni x (part x hx))
  · exact (uniform (realized m) q _ h).mpr uni

/-- Индексы здесь обозначают исключаемые ветви нового правила только
в испытании. Маска фиксируется до чтения проверяемого предложения. -/
def omit (g : Gate) (ns : Row) : Gate :=
  match g with
  | .stop .. => g
  | .ready m q b =>
    let rest := m.all.enum.filterMap (fun (i,p) => if ns.contains i then none else some p)
    match rest with
    | [] => halt .unsupported
    | p::ps => .ready ⟨p,ps⟩ q b

def simulate (k : Guard) : Sheet → Sheet
  | v::ns::s => record (omit (k v) ns) s
  | _ => record (halt .shape) []

/-- P144. Для фиксированного порядка день зачёта платежа учтён
либо ещё не учтён. Сверка остатков и статуса независима от порядка
получения версий в проверяющей программе. -/
def dueAfter (amount : Nat) : Pattern :=
  [due (before amount 17) 5,left 17 amount,zero]

def moment (t : Time) (paid slot : Nat) (later : Bool) : Menu :=
  if slot < 5 then rule [mark 3,zero,zero]
  else if t.cut < 41 then rule [mark 2,zero,mark 17]
  else rule (dueAfter (if t.cut = 41 ∧ later then 0 else paid))

def twoOrders (t : Time) (paid slot : Nat) : Menu :=
  join (moment t paid slot false) (moment t paid slot true)

theorem orders144 (t : Time) (paid slot : Nat) (s : Sheet) :
    accepts (factsP144 t paid slot askP144) s = true ↔
      valid (twoOrders t paid slot) s = true := by
  by_cases a : slot < 5
  · simp [factsP144,openCase,accepts,twoOrders,moment,before,a,repeat_branch]
  by_cases b : t.cut < 41
  · have sub : ¬41 ≤ t.cut := by omega
    simp [factsP144,openCase,accepts,twoOrders,moment,before,live,atMost,a,b,sub,repeat_branch]
  have sub : 41 ≤ t.cut := by omega
  by_cases c : t.cut = 41
  · by_cases d : paid = 0
    · subst paid
      simp [factsP144,openCase,accepts,twoOrders,moment,before,live,atMost,a,c,repeat_branch,dueAfter]
    · simp [factsP144,openCase,accepts,twoOrders,moment,before,live,atMost,a,c,d,repeat_branch,dueAfter]
  · simp [factsP144,openCase,accepts,twoOrders,moment,before,live,atMost,a,b,c,sub,repeat_branch,dueAfter]

theorem payment144 (amount : Nat) (r : Row) :
    Licensed (rule (dueAfter amount)) r ↔
    ∃ flag d, r = [flag,d,0] ∧ d + min amount 17 = 17 ∧
         ((flag = 0 ∧ d = 0) ∨ (flag = 5 ∧ 0 < d)) := by
  rw [singleton_iff]
  change (r = [min 5 (if decide (amount < 17) then 5 else 0),17-amount,0]) ↔ _
  by_cases h : amount < 17
  · simp [h]
    constructor
    · rintro rfl
      exact ⟨5,17-amount,rfl,by omega,Or.inr ⟨rfl,by omega⟩⟩
    · rintro ⟨f,d,rfl,he,hf⟩
      simp; omega
  · simp [h]
    constructor
    · rintro rfl
      exact ⟨0,17-amount,rfl,by omega,Or.inl ⟨rfl,by omega⟩⟩
    · rintro ⟨f,d,rfl,he,hf⟩
      simp; omega

end Ledger.Omission
