import Audit.OwnCopies
import Obligations.GuarantorLiability

namespace Obligations.Audit.RedressRecords
open IndependentGuarantee Variation GuarantorLiability OwnRecords OwnCopies
variable {K P : Type} [DecidableEq K] [DecidableEq P]
abbrev Row (K P : Type) := K × ReceiptOfRedress K P
abbrev Error := GuarantorLiability.Issue

theorem passed {α β : Type} {x : Except Error α} {f : α → Except Error β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ v, x = .ok v ∧ f v = .ok b := by
  cases x with
  | error => contradiction
  | ok v => exact ⟨v,rfl,h⟩

def step (x : Row K P) (seen : List (Row K P)) : Except Error (ForInStep (List (Row K P))) :=
  (OwnRecords.add x seen).mapError (fun _ => .duplicate)

theorem loop (xs seen : List (Row K P)) :
    List.forIn.loop step xs seen =
      (List.forIn.loop OwnRecords.add xs seen).mapError (fun _ => .duplicate) := by
  induction xs generalizing seen with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forIn.loop,List.forIn.loop]
    unfold step
    cases e : OwnRecords.add x seen with
    | error err => rfl
    | ok b =>
      cases b with
      | done => rfl
      | yield z => exact ih z

variable (e : Evidence K P) (g : Terms K P) (t : Moment)
def raw := e.redress.filter fun x => x.2.guarantee = g.id && x.2.cash = e.cash && byTime x.2.atTime t

theorem read : e.posted g t = (normalize (raw e g t)).mapError (fun _ => .duplicate) := by
  have eq : e.posted g t =
      (List.forIn.loop step (raw e g t) []).bind (fun ys => .ok ys) := by
    change (List.forIn.loop (m := Except Error) _ (raw e g t) ([] : List (Row K P))).bind _ = _
    congr 2
    funext x a
    obtain ⟨i,u⟩ := x
    unfold step OwnRecords.add
    dsimp only
    cases a.lookup i with
    | none => rfl
    | some v => cases h : (v != u) <;> simp [h] <;> rfl
  rw [eq,loop,OwnRecords.loop]
  cases List.forIn.loop OwnRecords.add (raw e g t) [] <;> rfl

theorem copy (xs : List (Row K P)) (h : e.posted g t = .ok xs) : Copy (raw e g t) xs := by
  rw [read] at h
  cases q : normalize (raw e g t) with
  | error err => rw [q] at h; contradiction
  | ok ys =>
    rw [q] at h
    change Except.ok ys = _ at h
    cases h
    exact kept _ _ q

def receipt (x : OwnAccount.Entry K P) : Row K P := (x.1,x.2.receipt)

theorem member (a : Cover.Account K P) (x : Row K P) :
    x ∈ raw (e.withCoverPayments a) g t ↔ x ∈ raw e g t ∨
      ∃ y ∈ OwnAccount.expenses a g e.cash t, receipt y = x := by
  have app (xs ys : List (Row K P)) : x ∈ xs ++ ys ↔ x ∈ xs ∨ x ∈ ys := by
    induction xs with
    | nil => simp
    | cons z zs ih => simp [ih,or_assoc]
  simp only [raw,Evidence.withCoverPayments,List.mem_filter,app,List.mem_map,
    OwnAccount.expenses,Bool.and_eq_true,decide_eq_true_eq,byTime,Bool.not_eq_true]
  constructor
  · rintro ⟨h,⟨gu,cu⟩,atT⟩
    rcases h with m | ⟨y,m,rfl⟩
    · exact .inl ⟨m,⟨gu,cu⟩,atT⟩
    exact .inr ⟨y,⟨m,⟨atT,gu⟩,cu⟩,rfl⟩
  · rintro (⟨m,c,h⟩ | ⟨y,⟨m,⟨h,gu⟩,cu⟩,rfl⟩)
    · exact ⟨.inl m,c,h⟩
    · exact ⟨.inr ⟨y,m,rfl⟩,⟨gu,cu⟩,h⟩

end Obligations.Audit.RedressRecords
