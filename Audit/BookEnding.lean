import Audit.PersonalLiquidationConsistency

namespace Obligations.Audit.BookEnding
open Discharge
open ClaimTransfer.Statutory (Evidence)
open Surety (Moment)
variable {P : Type} [DecidableEq P]

private theorem reverse_member {α : Type} (x : α) (xs : List α) :
    x ∈ xs.reverse ↔ x ∈ xs := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    have mem (l : List α) : x ∈ l ++ [y] ↔ x ∈ l ∨ x = y := by
      induction l with
      | nil => simp
      | cons a l step => simp [step,or_assoc]
    rw [List.reverse_cons,mem,ih]
    simp [or_comm]

private theorem member {α : Type} [BEq α] [LawfulBEq α] (x : α) (xs : List α) :
    x ∈ xs.eraseDups ↔ x ∈ xs := by
  have aux (ys acc : List α) : x ∈ List.eraseDups.loop ys acc ↔ x ∈ ys ∨ x ∈ acc := by
    induction ys generalizing acc with
    | nil => simp [List.eraseDups.loop,reverse_member]
    | cons y ys ih =>
      cases seen : acc.elem y <;> simp only [List.eraseDups.loop,seen,ih,List.mem_cons]
      · simp [or_assoc,or_left_comm,or_comm]
      · have m := List.mem_of_elem_eq_true seen
        constructor
        · exact fun h => h.imp_left Or.inr
        · rintro ((rfl|h)|h)
          · exact Or.inr m
          · exact Or.inl h
          · exact Or.inr h
  simpa [List.eraseDups] using aux xs []

def proofAt (b : Death.Bond P) : Evidence :=
  match b.requiresPerson, b.otherwiseInseparable with
  | .decided true x, .decided true y => .decided true (if x.before y then x else y)
  | .decided true x, _ | _, .decided true x => .decided true x
  | .decided false x, .decided false y => .decided false (if x.before y then y else x)
  | _, _ => .pending

variable (e : Death.Event P) (bond : Death.Bond P) (r : Liquidation.Registry P)
  (k : Target String P) (noOther : Evidence) (cut seen : Moment)
  (b out : Book String P)

def deathRow : Record String P :=
  ⟨bond.key,e.id,e.when,.whole,e.deathProved,.event (.code "418") (proofAt bond)⟩

def endRow : Record String P :=
  ⟨k,r.id,r.when,.whole,r.established,.event (.code "419") noOther⟩

theorem personal (ok : e.personalBook bond b cut seen = .ok out) (x : Record String P) :
    x ∈ out.records ↔
      (e.status bond cut seen = .ok .personallyEnded ∧ x = deathRow e bond) ∨ x ∈ b.records := by
  cases h : e.status bond cut seen with
  | error err => simp [Death.Event.personalBook,h,bind,Except.bind] at ok
  | ok status =>
    cases status <;> simp [Death.Event.personalBook,h,bind,Except.bind,pure,Except.pure,
      throw,MonadExcept.throw] at ok
    · subst out; simp [Book.throughDate]
    · cases f : b.findDuty bond.key <;> simp [f] at ok
      split at ok
      · cases ok
      split at ok
      · cases ok
      cases ok
      rw [member,List.mem_cons]
      simp only [Except.ok.injEq,true_and]
      rfl

theorem liquidated (ok : r.ordinaryDebt k b noOther cut seen = .ok out) (x : Record String P) :
    x ∈ out.records ↔
      (r.ended cut seen = .ok true ∧ x = endRow r k noOther) ∨ x ∈ b.records := by
  unfold Liquidation.Registry.ordinaryDebt at ok
  split at ok
  · cases ok
  cases h : r.ended cut seen with
  | error err => simp [h,bind,Except.bind,pure,Except.pure] at ok
  | ok flag =>
    cases flag <;> simp [h,bind,Except.bind,pure,Except.pure,throw,MonadExcept.throw] at ok
    · subst out; simp [Book.throughDate]
    · repeat' first | split at ok | contradiction
      cases ok
      rw [member,List.mem_cons]
      simp only [Except.ok.injEq,true_and]
      rfl

theorem order_independent (first second other : Book String P)
    (d : e.personalBook bond b cut seen = .ok first)
    (dl : r.ordinaryDebt k first noOther cut seen = .ok out)
    (l : r.ordinaryDebt k b noOther cut seen = .ok second)
    (ld : e.personalBook bond second cut seen = .ok other) (x : Record String P) :
    x ∈ out.records ↔ x ∈ other.records := by
  rw [liquidated _ _ _ _ _ _ _ dl,personal _ _ _ _ _ _ d,
      personal _ _ _ _ _ _ ld,liquidated _ _ _ _ _ _ _ l]
  exact or_left_comm

end Obligations.Audit.BookEnding
