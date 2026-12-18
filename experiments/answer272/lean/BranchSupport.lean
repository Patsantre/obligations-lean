import InterestProof
import Catalog
/-! Для каждой независимой двоичной развилки — все и только допустимые
сочетания. Уточнение фиксируется одновременно для всей строки.
Свидетель исхода не является параметром проверяющей программы. -/
namespace Ledger.Branch
open Interest Allocation
set_option autoImplicit false
set_option maxHeartbeats 6000000

def Entries (g : Gate) (r : Row) : Prop :=
  match g with
  | .ready m _ _ => Licensed m r
  | .stop .. => False

theorem interpretation (g : Gate) (ok : admissible g = true) (s : Sheet) :
    accepts g s = true ↔ ∀ r, r ∈ s ↔ Entries g r := by
  cases g with
  | stop => contradiction
  | ready m q b => exact criterion m s

theorem completeChoice (k : Nat) (hk : k ≤ 2) (p : Bool → Pattern)
    (r : Row) :
    Licensed (refineFact k (fun b => rule (p b))) r ↔
      ∃ b, Possible k b ∧ r = solution (p b) := by
  rw [all_versions k hk]
  simp only [singleton_iff]

theorem before_known (known value : Bool) (r : Row) (f : Bool → Menu) :
    Licensed (refineFact (if known then bit value else 2) f) r ↔
      ∃ b, (known = true → b = value) ∧ Licensed (f b) r := by
  cases known <;> cases value <;>
    simp [refineFact,bit,join_iff,both_bools]

theorem file002 (t : Time) (pub cost person : Nat) (r : Row) :
    Entries (factsP002 t pub cost person askP002) r ↔
    ∃ b : Bool, (visible t 8 = true → b = (person == 10)) ∧
      let owed := b && live t 6
      let reward := owed && on pub
      let expense := owed && on cost
      r = [put reward 30, put expense 8, put (reward || expense) 10] := by
  simp only [Entries,factsP002,openCase,before_known,singleton_iff]
  apply exists_congr
  intro b
  apply and_congr_right
  intro _
  generalize (b && live t 6 && on pub) = a
  generalize (b && live t 6 && on cost) = c
  cases a <;> cases c <;> rfl

theorem file007 (t : Time) (other obstacle : Nat) (r : Row) :
    Entries (factsP007 t other obstacle askP007) r ↔
      ∃ who, (who = 20 ∨ who = other) ∧
        let ready := other != 20 && on obstacle
        r = [who,bit (!(other != 20)),bit ready,put ready 60] := by
  simp only [factsP007,Entries,openCase,alternatives,join_iff,singleton_iff]
  generalize (other != 20 && on obstacle) = ready
  have line (w : Nat) :
      solution [mark w,holds (!(other != 20)),holds ready,triggered 2 60] =
      [w,bit (!(other != 20)),bit ready,put ready 60] := by cases ready <;> rfl
  simp only [line]
  constructor
  · rintro (h|h)
    · exact ⟨20,Or.inl rfl,h⟩
    · exact ⟨other,Or.inr rfl,h⟩
  · rintro ⟨who,e,h⟩
    rcases e with rfl|rfl
    · exact Or.inl h
    · exact Or.inr h

def Expenses (fee : Nat) (buyer clash : Bool) (r : Row) : Prop :=
  ∃ who vendor customer, r = [bit (!clash),1,who,vendor,customer] ∧
    vendor + customer = fee ∧
    ((buyer = true ∧ who = 20 ∧ vendor = 0) ∨
     (buyer = false ∧ who = 10 ∧ customer = 0))

theorem expense_line (fee : Nat) (buyer clash : Bool) (r : Row) :
    r = solution [holds (!clash),unit,mark (10 + put buyer 10),
      due (!buyer) fee,balance fee 3] ↔ Expenses fee buyer clash r := by
  change r = [bit (!clash),1,10+put buyer 10,min fee (put (!buyer) fee),
    fee - min fee (put (!buyer) fee)] ↔ _
  cases buyer
  · simp [put,Expenses]
    constructor
    · rintro rfl;exact ⟨10,fee,0,rfl,by omega,rfl,rfl⟩
    · rintro ⟨w,v,c,rfl,sum,rfl,rfl⟩
      simp at sum;rw [sum]
  · simp [put,Expenses]
    constructor
    · rintro rfl;exact ⟨20,0,fee,rfl,by omega,rfl,rfl⟩
    · rintro ⟨w,v,c,rfl,sum,rfl,rfl⟩
      simp at sum;rw [sum]

theorem file019 (t : Time) (statute clause force fee : Nat) (hf : force ≤ 2) (r : Row) :
    Entries (factsP019 t statute clause force fee askP019) r ↔
      ∃ mandatory, Possible force mandatory ∧
        Expenses fee (on clause && !(on statute && mandatory))
                     (on statute && on clause) r := by
  simp only [Entries,factsP019,openCase,all_versions force hf,singleton_iff,expense_line]

theorem conflict019 (fee : Nat) :
    let t : Time := ⟨20,0,20,0,0⟩
    let ask := fun force => Narrow.byFacts (factsP019 t 1 1 force fee askP019)
    ask 0 = readOne 20 ∧ ask 1 = readOne 10 ∧ ask 2 = .divided := by
  exact ⟨rfl,rfl,rfl⟩

end Ledger.Branch
