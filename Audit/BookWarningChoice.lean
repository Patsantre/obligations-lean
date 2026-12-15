import Audit.BookWarningTrace
namespace Obligations.Audit.BookWarning
open Surety
variable {K P : Type} [DecidableEq K] [DecidableEq P]

def initial (day repeated : Nat) (r : Surety.Remedy) : LedgerState :=
  ⟨day,r,repeated,0,0⟩

def works (day repeated : Nat) (es : List Transfer) (r : Surety.Remedy) :=
  ∃ t, replay (initial day repeated r) es = some t

theorem zero_only (s : LedgerState) (es : List Transfer) (r : Surety.Remedy)
    (zero : ∀ e ∈ es, e.cash = 0) :
    replay {s with choice := r} es =
      (replay s es).map fun t => {t with choice := r} := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    have x := zero e (by simp)
    have eq : update {s with choice := r} e = {update s e with choice := r} := by
      unfold update; split <;> rfl
    by_cases h : s.day ≤ e.day
    · simp [replay,step,x,h,eq,ih _ (fun k m => zero k (by simp [m]))]
    simp [replay,step,x,h]

theorem unique_choice (day repeated : Nat) (es : List Transfer) (r : Surety.Remedy)
    (possible : works day repeated es r) :
    (∀ v, works day repeated es v → v = r) ↔ ∃ e ∈ es, 0 < e.cash := by
  obtain ⟨t,ok⟩ := possible
  constructor
  · intro h
    apply Classical.byContradiction
    intro no
    have z : ∀ e ∈ es, e.cash = 0 :=
      fun e m => Nat.eq_zero_of_not_pos (fun x => no ⟨e,m,x⟩)
    have all (v : Surety.Remedy) : works day repeated es v := by
      have a := zero_only (initial day repeated r) es v z
      rw [ok] at a
      exact ⟨_,a⟩
    have e := (h .refundFromCreditor (all _)).trans (h .recourseAgainstDebtor (all _)).symm
    contradiction
  rintro ⟨e,m,h⟩ v ⟨u,hv⟩
  have a : allowed r e.party := (single_path _ _ _ ok).2 e m h
  have b : allowed v e.party := (single_path _ _ _ hv).2 e m h
  cases e.party <;> unfold allowed at a b <;> split at a <;> simp_all [allowed]

end Obligations.Audit.BookWarning
