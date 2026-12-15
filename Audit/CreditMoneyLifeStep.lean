import Audit.CreditMoneyLife

namespace Obligations.Audit.CreditMoneyLifeStep
open CreditMoneyCatalog CreditMoneyScan CreditMoneyLife CreditMoneyReplay
open CreditMoneyRegistry (Reading)
open Surety
variable {P : Type} [DecidableEq P] {k : Key P}

def permits (p : State k) (t : Moment) (v : Single k) :=
  match p with
  | .waiting => t.before (opens v)
  | _ => true

def present (s : Reading) (prev : Option Moment) (p : State k) (v : Single k) : Option (State k) :=
  match prev with
  | none => some (.live v (report v.frame))
  | some t =>
    if permits p t v then (available p v).bind (applyMoney s v)
    else none

def active (s : Reading) (prev : Option Moment) (p : State k) (v : Single k) (q : State k) :=
  match prev with
  | none => q = State.live v (report v.frame)
  | some t =>
    permits p t v = true ∧ ∃ n r, basis p v n ∧ payment s v n r ∧ q = State.live v r

theorem present_iff (s : Reading) (prev : Option Moment) (p : State k) (v : Single k) (q : State k) :
    present s prev p v = some q ↔ active s prev p v q := by
  cases prev with
  | none => simp [present,active,eq_comm]
  | some t =>
    simp only [present,active]
    split
    · rename_i h
      constructor
      · intro w
        cases e : available p v with
        | none => rw [e] at w; contradiction
        | some n =>
          rw [e] at w
          obtain ⟨r,m,eq⟩ := (money_iff ..).mp w
          exact ⟨h,n,r,(amount_iff ..).mp e,m,eq⟩
      rintro ⟨_,n,r,b,m,eq⟩
      rw [(amount_iff ..).mpr b]
      exact (money_iff ..).mpr ⟨r,m,eq⟩
    rename_i h
    simp [h]

def advance (s : Reading) (prev : Option Moment) (p : State k) (x : Slice P) : Option (State k) :=
  if k ∈ references x.book x.posts then
    match CreditMoneyScan.read x k with
    | .error _ => none
    | .ok e => present s prev p (single x k e)
  else pause p

def valid (s : Reading) (prev : Option Moment) (p : State k) (x : Slice P) (q : State k) :=
  (k ∉ references x.book x.posts ∧ quiet p q) ∨
    ∃ e : Entry x k, active s prev p (single x k e) q

theorem exact (s : Reading) (prev : Option Moment) (p : State k) (x : Slice P) (q : State k) :
    advance s prev p x = some q ↔ valid s prev p x q := by
  constructor
  · unfold advance
    split
    · cases  CreditMoneyScan.read x k with
      | error => intro w; contradiction
      | ok e => exact fun w => .inr ⟨e,(present_iff ..).mp w⟩
    rename_i h
    exact fun w => .inl ⟨h,(pause_iff ..).mp w⟩
  rintro (⟨h,w⟩|⟨e,w⟩)
  · rw [advance,if_neg h]
    exact (pause_iff ..).mpr w
  have mem := CreditMoneyComplete.found x e.val
  rw [e.property] at mem
  rw [advance,if_pos mem,returns x k e]
  exact (present_iff ..).mpr w

theorem retirement (s : Reading) (prev : Option Moment) (v : Single k)
    (r : CreditMoneySeries.Report Unit) (x : Slice P) (h : k ∉ references x.book x.posts)
    (q : State k) :
    valid s prev (.live v r) x q ↔
      q = .archived ∧ v.book.remaining k v.frame.time v.frame.time = .ok 0 ∧ (r ()).due = 0 := by
  rw [← exact,advance,if_neg h, pause_iff]
  have rem := (v.frame.rows ()).rem
  rw [v.frame.same] at rem
  change v.book.remaining k v.frame.time v.frame.time = .ok (due v.frame ()) at rem
  rw [rem]
  cases q <;> simp [quiet,closed]

theorem noReturn (s : Reading) (t : Moment) (x : Slice P) (h : k ∈ references x.book x.posts)
    (q : State k) : ¬ valid s (some t) .archived x q := by
  rintro (⟨no,_⟩|⟨_,_,n,r,b,_⟩)
  · exact no h
  exact b

end Obligations.Audit.CreditMoneyLifeStep
