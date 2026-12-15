import Audit.BookForfeitDays
namespace Obligations.Audit.BookForfeit
open Penalty CurrencyClause
variable {K P : Type}

def below (x y : Violations) :=
  (x.occurred = true → y.occurred = true) ∧ x.baseSum ≤ y.baseSum

def scaled (t : Tariff) (x : Violations) :=
  if x.occurred then t.scaledAt x.baseSum else 0

def charge (i : Incident K P) (t : Tariff) (p : Period) (day : Nat) (m : Mask) :=
  scaled t (tally i p day m)

theorem ordered (i : Incident K P) (p : Period) (day : Nat) (m n : Mask)
    (h : ∀ d, m d = true → n d = true) :
    below (tally i p day m) (tally i p day n) := by
  let f := fun a => addDay (resolve i a) p false
  suffices ∀ (l : List Nat) (x y : Violations), below x y →
      below (l.foldl (f m) x) (l.foldl (f n) y) from
    this (offsets p day) ⟨false,0⟩ ⟨false,0⟩ ⟨id, Nat.le_refl _⟩
  intro l
  induction l with
  | nil => exact fun _ _ e => e
  | cons j js ih =>
    intro x y he
    apply ih
    simp only [f,addDay,resolve]
    cases i.breachOn (p.firstDay+j) with
    | none => exact he
    | some b =>
      cases i.responsibleOn (p.firstDay+j) <;>
        cases a : m (p.firstDay+j) <;> cases c : n (p.firstDay+j) <;>
        simp_all [below] <;> omega

theorem scaled_le (t : Tariff) (x y : Violations) (h : below x y) :
    scaled t x ≤ scaled t y := by
  unfold scaled
  split
  next e =>
    rw [if_pos (h.1 e)]
    have a := Nat.mul_le_mul_right t.dailyBps h.2
    unfold Tariff.scaledAt
    cases t.totalCap <;> simp only [Option.elim] <;> omega
  next => exact Nat.zero_le _

theorem extremes (i : Incident K P) (t : Tariff) (p : Period) (d : Nat) (m : Mask) :
    charge i t p d (fun _ => false) ≤ charge i t p d m ∧
    charge i t p d m ≤ charge i t p d (fun _ => true) :=
  ⟨scaled_le t _ _ (ordered i p d _ _ (by simp)), scaled_le t _ _ (ordered i p d _ _ (by simp))⟩

def nominal (n : Nat) := Nominal.reduced n 10000 (by decide)

theorem exact_bounds (i : Incident K P) (s : Selected) (p : Period) (d : Nat) :
    i.assess s p d = ⟨nominal (charge i s.tariff p d (fun _ => false)),
                      nominal (charge i s.tariff p d (fun _ => true))⟩ := by
  unfold charge
  rw [endpoint,endpoint]
  rfl

theorem settled (i : Incident K P) (s : Selected) (p : Period) (d : Nat) (m : Mask) :
    (resolve i m).assess s p d =
      ⟨nominal (charge i s.tariff p d m),nominal (charge i s.tariff p d m)⟩ := by
  unfold Incident.assess
  rw [onDays i p d m m true (by simp)]
  rfl

end Obligations.Audit.BookForfeit
