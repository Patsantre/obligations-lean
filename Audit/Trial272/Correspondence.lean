import Audit.Trial272.Conduct
import Audit.Trial272.Ranks
import Audit.Trial272.Plea

/-!
Три условия заданы через Prop. Здесь доказывается соответствие между
исполняемыми ветвями и исходными логическими отношениями. Для встречного
требования доказательство охватывает произвольные натуральные суммы.
-/
namespace Obligations.Audit.Trial272.Correspondence

def occurred (ev : Input) (n : Nat) : Bool :=
  let day := ev.history.2.getD 0 0
  let who := ev.history.2.getD 1 0
  let shop := ev.history.2.getD 2 0
  n == shop && who == 10 && 3 ≤ day && day ≤ 12

theorem respected (ev : Input) :
    ((Conduct.P001.actual ev).getD 0 []).getD 0 0 = 1 ↔
    Content.Respected (fun n => occurred ev n = true) (.refrain 7) := by
  rw [← Conduct.respect]
  change bit (Conduct.keeps (occurred ev) (.refrain 7)) = 1 ↔ _
  cases Conduct.keeps (occurred ev) (.refrain 7) <;> decide

theorem opening (ev : Input) (h : occurred ev 7 = true) :
    ((Conduct.P001.actual ev).getD 0 []).getD 0 0 ≠ 1 :=
  fun holds => openingDefeatsRestraint _ _ h ((respected ev).mp holds)

open BookRanks
def involved (p : Pact Nat Nat Nat) (n : Nat) :=
  n == p.senior || p.junior.any (fun j => j.holder == n)

theorem bound_iff (p : Pact Nat Nat Nat) (n : Nat) :
    involved p n = true ↔ bound p n := by
  simp only [involved,bound,Bool.or_eq_true,beq_iff_eq,List.any_eq_true]

theorem restriction (ev : Input) :
    let who := ev.history.2.getD 0 0
    let info := on (ev.history.2.getD 1 0)
    let aimed := on (ev.history.2.getD 2 0)
    let p := Ranks.ledger Ranks.bankA Ranks.bankB 30 info false
    ((Ranks.P018.actual ev).getD 0 []).getD 1 0 = 1 ↔ prohibited p who (aimed = true) := by
  let p := Ranks.ledger Ranks.bankA Ranks.bankB 30 (on (ev.history.2.getD 1 0)) false
  let who := ev.history.2.getD 0 0
  let aimed := on (ev.history.2.getD 2 0)
  change bit (involved p who && aimed) = 1 ↔ bound p who ∧ aimed = true
  rw [← bound_iff,← Bool.and_eq_true]
  cases involved p who && aimed <;> decide

theorem outsider (ev : Input) :
    ((Ranks.P018.actual ev).getD 0 []).getD 2 0 = 0 := by
  let p := Ranks.ledger Ranks.bankA Ranks.bankB 30 (on (ev.history.2.getD 1 0)) false
  change bit (involved p 10) = 0
  cases h : involved p 10 with
  | false => rfl
  | true => exact False.elim (Ranks.P018.independentOfNotice _ ((bound_iff ..).mp h))

private theorem in_range (n x : Nat) : x ∈ List.range n ↔ x < n := by
  have aux (k : Nat) (ys : List Nat) : x ∈ List.range.loop k ys ↔ x < k ∨ x ∈ ys := by
    induction k generalizing ys with
    | zero => simp [List.range.loop,Nat.not_lt_zero]
    | succ k ih =>
      rw [List.range.loop,ih,List.mem_cons,← or_assoc]
      have r : x < k ∨ x = k ↔ x < k+1 := by omega
      rw [r]
  simpa [List.range] using aux n []

private theorem filtered (f : Nat → Option Record) (l : List Nat) (z : Record) :
    z ∈ l.filterMap f ↔ ∃ k ∈ l, f k = some z := by
  induction l with
  | nil => simp [List.filterMap]
  | cons x xs ih =>
    cases eq : f x <;> simp [List.filterMap,eq,List.mem_cons,ih,or_and_right,exists_or,eq_comm]

def pooling (a b budget : Nat) : Outcomes :=
  Plea.P104.actual (hearing Plea.P104.docketKey [a,b,budget] 20 20 0)

theorem shared (a b budget x y used : Nat) :
    [x,y,used] ∈ pooling a b budget ↔
    BookSubrogation.shared a b budget x y ∧ used = min budget (a+b) := by
  let f := fun k =>
    let u := a-k
    let v := min budget (a+b)-u
    if u≤min budget (a+b) && v≤b then some [k,b-v,u+v] else none
  change [x,y,used] ∈ (List.range (a+1)).filterMap f ↔ _
  rw [filtered,BookSubrogation.shared_iff]
  constructor
  · rintro ⟨k,mem,eq⟩
    rw [in_range] at mem
    simp only [f, Bool.and_eq_true,decide_eq_true_eq] at eq
    split at eq
    · simp only [Option.some.injEq,List.cons.injEq] at eq
      omega
    · contradiction
  · rintro ⟨⟨xle,yle,account⟩,same⟩
    have v : min budget (a+b) - (a-x) = b-y := by omega
    refine ⟨x,(in_range ..).mpr (by omega),?_⟩
    simp only [f,v,Bool.and_eq_true,decide_eq_true_eq]
    split
    · have e : b-(b-y)=y := by omega
      have k : a-x+(b-y)=used := by omega
      rw [e,k]
    · omega

theorem attainable (a b q x : Nat) :
    (∃ y, [x,y,min q (a+b)] ∈ pooling a b q) ↔ a-q ≤ x ∧ x ≤ min a (a+b-q) := by
  simp only [shared,and_true,BookSubrogation.can_refuse]

end Obligations.Audit.Trial272.Correspondence
