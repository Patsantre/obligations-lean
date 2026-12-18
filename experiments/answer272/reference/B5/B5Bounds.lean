import B5Facts
namespace B5
open Obligations Obligations.Audit Obligations.Audit.Trial272 BookBeneficiary

def upto : Nat → List Nat
  | 0 => [0]
  | n+1 => (n+1)::upto n

theorem inRange (n i : Nat) : i ∈ upto n ↔ i ≤ n := by
  induction n with
  | zero => simp [upto]
  | succ n ih => simp [upto,ih]; omega

/-- Второй метод P139. К каждой оценке добавляем по очереди все целые
суммы и проверяем совместимость встречных ограничений. -/
def feasible (paid loss : Nat) (xs : List Point) (probe : Nat) : List Nat :=
  (upto loss).filter fun n => check (⟨probe,n⟩ :: anchors paid loss xs)

theorem allAndOnly (paid loss : Nat) (xs : List Point) (probe n : Nat) (t : probe ≤ paid) :
    n ∈ feasible paid loss xs probe ↔
    ∃ f, consistent paid loss xs f ∧ f probe = n := by
  rw [possible _ _ _ _ _ t, feasible, List.mem_filter, inRange, check_iff, BookBeneficiary.insert,
    upper_ge]
  exact ⟨fun ⟨a,b,c,d⟩ => ⟨b,c,a,d⟩,fun ⟨b,c,a,d⟩ => ⟨a,b,c,d⟩⟩

theorem realized (paid loss n : Nat) (xs : List Point) (h : n ≤ paid)
    (ok : compatible (anchors paid loss xs)) :
    lower (anchors paid loss xs) n ∈ feasible paid loss xs n ∧
    upper (anchors paid loss xs) n loss ∈ feasible paid loss xs n := by
  have u := nonempty paid loss xs n h ok
  rw [allAndOnly _ _ _ _ _ h, allAndOnly _ _ _ _ _ h, possible _ _ _ _ _ h, possible _ _ _ _ _ h]
  exact ⟨⟨ok,Nat.le_refl _,u⟩,⟨ok,u,Nat.le_refl _⟩⟩

def bySearch (p z i : Nat) : Outcomes :=
  let xs := feasible 130 60 [⟨40,30⟩,⟨p,z⟩] i
  match xs.reverse.head?, xs.head? with
  | some a, some b => [[1,a,b,60-b,60-a]]
  | _, _ => [[0,0,0,0,0]]

theorem tailAt (p v : Nat) (low : 30 ≤ p) (high : p ≤ 40) :
    (∃ f, consistent 130 60 [⟨40,30⟩,⟨50,p⟩] f ∧ f 60 = v) ↔ p ≤ v ∧ v ≤ p+10 := by
  rw [possible _ _ _ _ _ (by decide)]
  simp [compatible, anchors, fits, lower, upper, Nat.max_le, Nat.le_min]
  omega

theorem tailInDocket :
    bySearch 50 30 60 = [[1,30,40,20,30]] ∧
    bySearch 50 40 60 = [[1,40,50,10,20]] := by
  constructor <;> rfl

/-- Совпадение суммы сверх покрытия не требует тождества правовой базы. -/
theorem sameLoss (a b loss : Nat) (h : a ≤ b) :
    loss - a = loss - b ↔ a = b ∨ loss ≤ a := by omega

def paidOut (giver award damages : Nat) : Record :=
  let kept := if giver == 1 then award else 0
  [50-kept,kept,award-kept,1,damages,award+damages]

def agreement (giver loss absence mode : Nat) : Outcomes :=
  let award := if absence == 1 then 25 else 50
  let opts := if mode == 1 then [50] else if mode == 2 then [award] else [50,award]
  match (opts.map (fun k => paidOut giver award (loss-k))).eraseDups with
  | [r] => [r]
  | _ =>
    let kept := if giver == 1 then award else 0
    [[50-kept,kept,award-kept,0,0,0]]

theorem halfLimit (lost giver : Nat) :
    (paidOut giver 25 (lost-50) = paidOut giver 25 (lost-25)) ↔ lost ≤ 25 := by
  simp [paidOut]
  omega
end B5
