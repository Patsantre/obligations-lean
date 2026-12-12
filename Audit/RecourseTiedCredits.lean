import Audit.RecourseFirstPayment

namespace Obligations.Audit.RecourseTiedCredits
open PluralObligation Recourse

abbrev Receipt (n : Nat) := Fin n × Nat

def total : List (Receipt n) → Nat
  | [] => 0
  | r :: rs => r.2 + total rs

def applyRows (b : External n face) (rows : List (Receipt n)) :=
  rows.foldl (fun s r => s.post r.1 r.2) b

/-- Все взаимные порядки двух групп поступлений в одну отметку времени.
Внутри каждой группы сохраняется записанная последовательность. -/
inductive Merge : List α → List α → List α → Prop
  | done : Merge [] [] []
  | left : Merge x y z → Merge (r::x) y (r::z)
  | right : Merge x y z → Merge x (r::y) (r::z)

private theorem leftFirst (x y : List α) : Merge x y (x++y) := by
  induction x with
  | nil => induction y with | nil => exact .done | cons r rs ih => exact .right ih
  | cons r rs ih => exact .left ih

private theorem flip (h : Merge x y z) : Merge y x z := by
  induction h with
  | done => exact .done
  | left _ ih => exact .right ih
  | right _ ih => exact .left ih

private theorem step (b : External n face) (r : Receipt n) (i : Fin n) :
    (b.post r.1 r.2).remaining = b.remaining - r.2 ∧
    (b.post r.1 r.2).attributed i = b.attributed i + (if r.1 = i then min b.remaining r.2 else 0) := by
  have cap : b.creditable r.1 r.2 = min b.remaining r.2 := by simp [Account.creditable,Account.claimAmount,Nat.min_comm]
  have eq := b.conserved r.1 r.2
  rw [cap] at eq
  refine ⟨by omega,?_⟩
  by_cases same : r.1 = i <;> simp [Account.post,Account.attributed,same,Nat.add_comm,← cap]

private theorem remaining (b : External n face) (rows : List (Receipt n)) :
    (applyRows b rows).remaining = b.remaining - total rows := by
  induction rows generalizing b with
  | nil => simp [applyRows,total]
  | cons r rs ih => exact (ih (b.post r.1 r.2)).trans (by rw [(step b r r.1).1,total,Nat.sub_sub])

private theorem single (b : External n face) (i : Fin n) (rows : List (Receipt n)) (own : Bool)
    (all : ∀ r ∈ rows, (r.1 = i ↔ own = true)) :
    (applyRows b rows).attributed i = b.attributed i + (if own then min b.remaining (total rows) else 0) := by
  induction rows generalizing b with
  | nil => cases own <;> simp [applyRows,total]
  | cons r rs ih =>
    change (applyRows (b.post r.1 r.2) rs).attributed i = _
    rw [ih _ (fun v mem => all v (.tail _ mem)),(step b r i).1,(step b r i).2,total]
    simp only [all r (.head _)]
    cases own <;> simp <;> omega

theorem extremes (b : External n face) (i : Fin n) (x y : List (Receipt n))
    (mine : ∀ r ∈ x, r.1 = i) (others : ∀ r ∈ y, r.1 ≠ i) :
    (applyRows b (x++y)).attributed i = b.attributed i + min b.remaining (total x) ∧
    (applyRows b (y++x)).attributed i = b.attributed i + min (b.remaining - total y) (total x) := by
  have own (s : External n face) := single s i x true (fun r mem => ⟨fun _ => rfl,fun _ => mine r mem⟩)
  have rest (s : External n face) := single s i y false (fun r mem => by simp [others r mem])
  have append (a c : List (Receipt n)) : applyRows b (a++c) = applyRows (applyRows b a) c := List.foldl_append ..
  simp only [append,rest,own,remaining,if_true,Bool.false_eq_true,if_false,Nat.add_zero, and_self]

theorem bounds (b : External n face) (i : Fin n) (mix : Merge x y z)
    (mine : ∀ r ∈ x, r.1 = i) (others : ∀ r ∈ y, r.1 ≠ i) :
    let actual := (applyRows b z).attributed i
    b.attributed i + min (b.remaining - total y) (total x) ≤ actual ∧
    actual ≤ b.attributed i + min b.remaining (total x) ∧
    (applyRows b z).remaining = b.remaining - (total x + total y) := by
  induction mix generalizing b with
  | done => simp [applyRows,total]
  | @left xs ys zs r _ ih =>
    obtain ⟨lo,hi,rem⟩ := ih (b.post r.1 r.2) (fun v mem => mine v (.tail _ mem)) others
    rw [(step b r i).1,(step b r i).2,if_pos (mine r (.head _))] at lo hi
    rw [(step b r i).1] at rem
    change _ ≤ (applyRows (b.post r.1 r.2) zs).attributed i ∧ (applyRows (b.post r.1 r.2) zs).attributed i ≤ _ ∧ (applyRows (b.post r.1 r.2) zs).remaining = _
    simp only [total]; omega
  | @right xs ys zs r _ ih =>
    obtain ⟨lo,hi,rem⟩ := ih (b.post r.1 r.2) mine (fun v mem => others v (.tail _ mem))
    rw [(step b r i).1,(step b r i).2,if_neg (others r (.head _))] at lo hi
    rw [(step b r i).1] at rem
    change _ ≤ (applyRows (b.post r.1 r.2) zs).attributed i ∧ (applyRows (b.post r.1 r.2) zs).attributed i ≤ _ ∧ (applyRows (b.post r.1 r.2) zs).remaining = _
    simp only [total]; omega

def full (b : External n face) (i : Fin n) (rows : List (Receipt n)) :=
  (applyRows b rows).remaining = 0 ∧ (applyRows b rows).attributed i = face

/-- Возможность и неизбежность полного исполнения выбранным лицом
определяются двумя достижимыми крайними порядками. -/
theorem full_orders (b : External n face) (i : Fin n) (x y : List (Receipt n))
    (mine : ∀ r ∈ x, r.1 = i) (others : ∀ r ∈ y, r.1 ≠ i)
    (cap : b.attributed i + b.remaining ≤ face) :
    ((∃ z, Merge x y z ∧ full b i z) ↔ full b i (x++y)) ∧
    ((∀ z, Merge x y z → full b i z) ↔ full b i (y++x)) := by
  have high := leftFirst x y
  have low := flip (leftFirst y x)
  obtain ⟨largest,smallest⟩ := extremes b i x y mine others
  have limit := bounds b i high mine others
  have floor := bounds b i low mine others
  constructor
  · constructor
    · rintro ⟨z,mix,hz,paid⟩
      obtain ⟨_,bound,rest⟩ := bounds b i mix mine others
      exact ⟨limit.2.2.trans (rest.symm.trans hz),by omega⟩
    · intro yes; exact ⟨_,high,yes⟩
  · constructor
    · intro all; exact all _ low
    · rintro ⟨hz,paid⟩ z mix
      obtain ⟨bound,hi,rest⟩ := bounds b i mix mine others
      exact ⟨rest.trans (floor.2.2.symm.trans hz),by omega⟩

open Consistency SolidaryPaymentHistory
open Surety (Moment)

def appendAt (h : SolidaryPaymentHistory.History P n face) (t : Moment) (rows : List (Receipt n)) :=
  {h with events := h.events ++ rows.map (fun (r : Receipt n) => (t,Account.ExternalEvent.satisfied r.1 r.2))}

theorem book_append (h : SolidaryPaymentHistory.History P n face) (t : Moment) (rows : List (Receipt n)) :
    PluralConsistency.ledger (outside (appendAt h t rows)) t = applyRows (PluralConsistency.ledger (outside h) t) rows := by
  have vis : t.before t = false := by simp [Moment.before]
  let stamped := fun (r : Receipt n) => (t,Account.ExternalEvent.satisfied r.1 r.2)
  have visible (rs : List (Moment × Account.ExternalEvent n)) :
      (rs ++ rows.map stamped).filter (fun r => !t.before r.1) =
      rs.filter (fun r => !t.before r.1) ++ rows.map stamped := by
    have tail : (rows.map stamped).filter (fun r => !t.before r.1) = rows.map stamped := by
      induction rows with
      | nil => rfl
      | cons r rs ih => simp [List.filter,stamped,vis] at ih ⊢; exact ih
    induction rs with
    | nil => exact tail
    | cons r rs ih => cases early : t.before r.1 <;> simp [List.filter,early,ih]
  change ((List.map Prod.snd ((h.events ++ rows.map stamped).filter _)).foldl _ _) = _
  rw [visible,List.map_append,List.foldl_append]
  clear visible
  let opening := PluralConsistency.ledger (outside h) t
  have run (b : External n face) : ((rows.map stamped).map Prod.snd).foldl Account.afterEvent b = applyRows b rows := by
    induction rows generalizing b with
    | nil => rfl
    | cons r _ ih => exact ih (b.post r.1 r.2)
  exact run opening

private theorem member_le_sum (f : Fin n → Nat) (i : Fin n) : f i ≤ sumMembers n f := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases (Nat.le_add_right ..) (fun j => ?_) i
    exact Nat.le_trans (ih (fun k => f k.succ) j) (Nat.le_add_left ..)

/-- Проверка двух порядков даёт точные ответы для всех перемежений
по зарегистрированной модели полного регресса. -/
theorem journal_orders (h : SolidaryPaymentHistory.History P n face) (cut known : Moment)
    (clock : known.before cut = false) (grounds : PluralConsistency.applicable h.grounds)
    (x y : List (Receipt n)) (mine : ∀ r ∈ x, r.1 = h.payer) (others : ∀ r ∈ y, r.1 ≠ h.payer) :
    let possible := fun rows => ∃ o, Consistency.Composition.Witness pairModel
      (RecourseFirstPayment.atCut (appendAt h cut rows) cut known) o
    ((∃ z, Merge x y z ∧ possible z) ↔ possible (x++y)) ∧
    ((∀ z, Merge x y z → possible z) ↔ possible (y++x)) := by
  dsimp only
  let b : External n face := PluralConsistency.ledger (outside h) cut
  have law (rows : List (Receipt n)) :
      (∃ o, Consistency.Composition.Witness pairModel (RecourseFirstPayment.atCut (appendAt h cut rows) cut known) o) ↔
        full b h.payer rows := by
    rw [← RecourseFirstPayment.ready_exact (appendAt h cut rows) cut known clock grounds]
    simp only [RecourseFirstPayment.ready,decide_eq_true_eq,book_append]
    rfl
  simp only [law]
  obtain ⟨credited,all⟩ := ledger_totals (outside h) cut
  have bounded := member_le_sum b.attributed h.payer
  change sumMembers n b.attributed = b.received at credited
  change b.received + b.remaining = face at all
  exact full_orders b h.payer x y mine others (by omega)

private def prior : External 2 100 := (Account.start _).post 0 70
private def ownRows : List (Receipt 2) := [(0,10),(0,20)]
private def otherRows : List (Receipt 2) := [(1,15)]

example : full prior 0 (ownRows ++ otherRows) ∧ ¬ full prior 0 (otherRows ++ ownRows) ∧
    (applyRows prior [(0,10),(1,15),(0,20)]).remaining = 0 ∧
    (applyRows prior [(0,10),(1,15),(0,20)]).attributed 0 = 85 := by
  exact ⟨⟨rfl,rfl⟩,fun h => (by decide : ¬85 = 100) h.2,rfl,rfl⟩

end Obligations.Audit.RecourseTiedCredits
