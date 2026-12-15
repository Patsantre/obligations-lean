import Audit.IntercreditorConsistency
import Audit.JointComposition
namespace Obligations.Audit.BookRanks
open Consistency Composition

open Intercreditor
/- С. 40–42. Один должник, однородные денежные требования, один старший
кредитор. Каждая строка представляет отдельное исходное требование младшего
и один платёж по нему. Суммы фактических перечислений на один срез. -/
structure Row where
  opening : Nat
  paid : Nat
  promised : Nat
  sent : Nat
  paidLe : paid ≤ opening
  shareLe : promised ≤ paid
  sentLe : sent ≤ promised

def total (f : Row → Nat) (rows : List Row) := rows.foldr (fun r n => f r + n) 0
def due (r : Row) := r.opening - r.paid + r.sent
def pending (r : Row) := r.promised - r.sent

theorem row_balance (r : Row) :
    due r + r.paid = r.opening + r.sent ∧ pending r + r.sent = r.promised := by
  have a := r.paidLe
  have b := r.sentLe
  unfold due pending
  omega

variable (face : Nat) (rows : List Row)

theorem totals :
    total due rows + total Row.paid rows = total Row.opening rows + total Row.sent rows ∧
    total pending rows + total Row.sent rows = total Row.promised rows ∧
    total Row.promised rows ≤ total Row.paid rows ∧
    total Row.paid rows ≤ total Row.opening rows := by
  induction rows with
  | nil => exact ⟨rfl,rfl,Nat.le_refl _,Nat.le_refl _⟩
  | cons r rs ih =>
    obtain ⟨a,b,c,d⟩ := ih
    obtain ⟨e,f⟩ := row_balance r
    have g := r.shareLe
    have h := r.paidLe
    simp only [total,List.foldr] at *
    omega

/-- Общая позиция резервирует только остаток требования старшего банка. -/
def matchesRows (p : Position) :=
  p.claims.senior + total Row.sent rows = face ∧
  p.claims.junior = total due rows ∧ p.stillToForward = total pending rows

theorem possible_exact :
    (∃ p, matchesRows face rows p) ↔ total Row.promised rows ≤ face := by
  obtain ⟨_,sum,_,_⟩ := totals rows
  constructor
  · rintro ⟨p,h,_,e⟩
    have cap := p.covered
    omega
  intro le
  exact ⟨⟨⟨face - total Row.sent rows,total due rows⟩,total pending rows,by change total pending rows ≤ face - total Row.sent rows; omega⟩,
    ⟨Nat.sub_add_cancel (by omega : total Row.sent rows ≤ face),rfl,rfl⟩⟩

theorem unique (p q : Position) (hp : matchesRows face rows p) (hq : matchesRows face rows q) :
    p = q := by
  rcases p with ⟨⟨a,b⟩,c,_⟩
  rcases q with ⟨⟨d,e⟩,f,_⟩
  simp only [matchesRows] at hp hq
  have x : a = d := by omega
  have y : b = e := by omega
  have z : c = f := by omega
  subst d; subst e; subst f; rfl

theorem once (p : Position) (h : matchesRows face rows p) :
    p.claims.total + total Row.paid rows = face + total Row.opening rows := by
  have eq := (totals rows).1
  unfold Claims.total
  unfold matchesRows at h
  omega

def combine (cap : total Row.promised rows ≤ face) : Position :=
  let r : Receipt ⟨face,total Row.opening rows⟩ := ⟨total Row.paid rows,(totals rows).2.2.2⟩
  let p := r.allocate (total Row.promised rows) (totals rows).2.2.1 cap
  p.forward (total Row.sent rows) (by
    change total Row.sent rows ≤ total Row.promised rows
    have h := (totals rows).2.1
    omega)

theorem combine_exact (cap : total Row.promised rows ≤ face) :
    matchesRows face rows (combine face rows cap) := by
  obtain ⟨a,b,_,d⟩ := totals rows
  simp only [matchesRows,combine,Receipt.allocate,Position.forward]
  omega

theorem extension (extra : List Row) (p : Position) (h : matchesRows face rows p) :
    (∃ q, matchesRows face (rows ++ extra) q) ↔
      total Row.promised extra + p.stillToForward ≤ p.claims.senior := by
  have add (xs : List Row) : total Row.promised (xs ++ extra) =
      total Row.promised xs + total Row.promised extra := by
    induction xs with
    | nil => simp [total]
    | cons x xs ih => change x.promised + total Row.promised (xs ++ extra) = x.promised + total Row.promised xs + total Row.promised extra; rw [ih,Nat.add_assoc]
  rw [possible_exact,add]
  have sum := (totals rows).2.1
  unfold matchesRows at h
  omega

end Obligations.Audit.BookRanks
