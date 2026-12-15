import Audit.BookLodgeTraceCut
namespace Obligations.Audit.BookLodgeTrace
open Deposit BookLodging
variable {v : Venue} {day : Nat}

def openStage (s : Stage) := s = .held ∨ s = .creditor ∨ s = .debtor

def requests (xs : Rows) := ∀ row ∈ xs, row.2 ≠ .payCreditor ∧ row.2 ≠ .refundDebtor

def ordered : Nat → Rows → Prop
  | _, [] => True
  | t, (k,_) :: xs => t ≤ k ∧ ordered k xs

def asks (xs : Rows) (e : Event) := ∃ k, (k,e) ∈ xs

theorem pending (s : Stage) (last : Nat) (xs : Rows) (o : openStage s) (r : requests xs)
    (dates : ordered last xs) :
    ∃ q, trace last s xs = some q ∧ openStage q ∧
      (q = .debtor ↔ s = .debtor ∨ asks xs .debtorAsks) ∧
      (q = .held ↔ s = .held ∧ ¬ asks xs .debtorAsks ∧ ¬ asks xs .creditorAsks) := by
  induction xs generalizing last s with
  | nil => exact ⟨s,rfl,o,by simp [asks],by simp [asks]⟩
  | cons row xs ih =>
    obtain ⟨t,e⟩ := row
    have allowed := r (t,e) (by simp)
    have rest : requests xs := fun x h => r x (List.mem_cons.mpr (.inr h))
    obtain ⟨a,b⟩ := dates
    obtain ⟨u,v,w⟩ : ∃ u, advance s e = some u ∧ openStage u := by
      rcases o with rfl|rfl|rfl <;> cases e <;> simp [advance,openStage] at allowed ⊢
    obtain ⟨q,h,g,d,k⟩ := ih u t w rest b
    refine ⟨q,by simp [trace,a,v,h],g,?_⟩
    rw [d,k]
    rcases o with rfl|rfl|rfl <;> cases e <;> simp [advance] at allowed v <;> subst u <;>
      simp [asks,List.mem_cons,exists_or,or_assoc]


/-- Alternative reading: without a payout each applicant remains eligible. -/
def eligible (xs : Rows) (who : Payee) :=
  match who with
  | .debtor => asks xs .debtorAsks
  | .creditor => asks xs .creditorAsks

theorem divergence (last : Nat) (xs : Rows) (r : requests xs) (dates : ordered last xs) :
    (trace last .held xs = some .debtor ↔ eligible xs .debtor) ∧
    (trace last .held xs = some .creditor ↔ eligible xs .creditor ∧ ¬ eligible xs .debtor) ∧
    ((eligible xs .creditor ∧ trace last .held xs ≠ some .creditor) ↔
      asks xs .creditorAsks ∧ asks xs .debtorAsks) := by
  obtain ⟨q,h,o,e,u⟩ := pending .held last xs (.inl rfl) r dates
  simp only [h,Option.some.injEq,eligible]
  simp at e u
  rcases o with rfl|rfl|rfl <;> simp at e u ⊢ <;> simp_all

end Obligations.Audit.BookLodgeTrace
