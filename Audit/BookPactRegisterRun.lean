import Audit.BookPactRegisterCapacity
namespace Obligations.Audit.BookPactRegister
open BookRanks Intercreditor

abbrev Limits := String → Nat
def debit (lim : Limits) (who : String) (n : Nat) : Limits :=
  fun w => lim w - (if who == w then n else 0)

def run (p : Position) (lim : Limits) : Stream → Prop
  | [] => True
  | (w,n) :: xs => n ≤ lim w ∧ ∃ h : n ≤ p.stillToForward,
    run (p.forward n h) (debit lim w n) xs

theorem runExact (p : Position) (lim : Limits) (xs : Stream) :
    run p lim xs ↔ volume xs ≤ p.stillToForward ∧ ∀ w, paid w xs ≤ lim w := by
  induction xs generalizing p lim with
  | nil => simp [run,paid,volume,sumBy]
  | cons e xs ih =>
    obtain ⟨a,n⟩ := e
    rw [run]
    change _ ↔ n + volume xs ≤ p.stillToForward ∧ _
    constructor
    · rintro ⟨one,h,more⟩
      obtain ⟨cap,each⟩ := (ih ..).mp more
      change volume xs ≤ p.stillToForward - n at cap
      refine ⟨by omega,?_⟩
      intro w
      have next := each w
      by_cases eq : a = w
      · subst w
        simp [paid,debit,sumBy] at next ⊢
        omega
      simpa [paid,debit,sumBy,eq] using next
    rintro ⟨cap,each⟩
    have first := each a
    simp [paid,sumBy] at first
    refine ⟨by omega,by omega,(ih ..).mpr ⟨?_,?_⟩⟩
    · change volume xs ≤ p.stillToForward - n
      omega
    intro w
    have e := each w
    simp only [paid,debit,sumBy] at e ⊢
    omega

def limits (v : Version) : Limits := fun w => (line v w).left
def allowed (v : Version) (xs : Stream) :=
  xs.all fun e => decide (paid e.1 xs ≤ limits v e.1)

theorem allowedExact (v : Version) (xs : Stream) :
    allowed v xs = true ↔ ∀ w, paid w xs ≤ limits v w := by
  simp only [allowed,List.all_eq_true,decide_eq_true_eq]
  constructor
  · intro all w
    by_cases hit : ∃ e ∈ xs, e.1 = w
    · obtain ⟨e,h,rfl⟩ := hit
      exact all e h
    have zero : paid w xs = 0 := by
      clear all
      induction xs with
      | nil => rfl
      | cons e xs ih =>
        obtain ⟨a,n⟩ := e
        have no : a ≠ w := fun e => hit ⟨(a,n),by simp,e⟩
        have rest := ih (fun ⟨x,h,b⟩ => hit ⟨x,List.mem_cons_of_mem _ h,b⟩)
        simpa [paid,sumBy,no] using rest
    rw [zero]
    exact Nat.zero_le _
  exact fun all e _ => all e.1

theorem posting (v : Version) (q : Position) (ok : valid (pact v) q) (xs : Stream) :
    run q (limits v) xs ↔ allowed v xs = true := by
  rw [runExact,allowedExact]
  refine ⟨fun h => h.2,fun h => ⟨?_,h⟩⟩
  have e : q.stillToForward = (totalsOf v).pending := congrArg Summary.pending (readExact v q ok)
  rw [e]
  exact fits v xs h

end Obligations.Audit.BookPactRegister
