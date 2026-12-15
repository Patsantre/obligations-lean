import Audit.BookCellConflict
namespace Obligations.Audit.BookCell
open EvidenceCopies
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 512
open BookIndemnity BookApportion

def inspectPhase (ls : Schedule) (a : Rules) (acc : Accounts) (c : Caps) (xs scope : Book) :=
  audit acc xs && run ls a acc c xs scope

theorem inspect_exact (ls : Schedule) (a : Rules) (acc : Accounts) (c : Caps) (xs scope : Book)
    (incl : ∀ r ∈ xs, r ∈ scope) (hd : ∀ p, live scope p → distinct (ls p).keys) :
    inspectPhase ls a acc c xs scope = true ↔ ∃ f v, phase ls a acc c xs scope f v := by
  rw [inspectPhase,Bool.and_eq_true,audit_exact]
  constructor
  · exact fun ⟨ok,h⟩ => (phase_exact _ _ _ _ _ _ ok incl hd).mp h
  rintro ⟨f,v,h⟩
  exact ⟨h.1.1,(phase_exact _ _ _ _ _ _ h.1.1 incl hd).mpr ⟨f,v,h⟩⟩

def pin (a : Rules) (p id j : String) (n : Nat) : Rules :=
  fun q k i m => a q k i m && decide (q = p → k = id → i = j → m = n)

theorem pin_iff (a : Rules) (ls : Schedule) (xs scope : Book) (v : Tables)
    (r : Line) (mem : r ∈ compact xs) (present : live scope r.body.pool)
    (j : String) (col : j ∈ (ls r.body.pool).keys) (n : Nat) :
    (∀ p, live scope p → guarded p (pin a r.body.pool r.key j n p) (ls p).keys (compact xs) (v p))
      ↔ (∀ p, live scope p → guarded p (a p) (ls p).keys (compact xs) (v p)) ∧
          v r.body.pool r.key j = n := by
  simp only [guarded,pin,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · intro h
    exact ⟨fun p hp x hx e i hi => (h _ hp _ hx e _ hi).1,
      (h _ present r mem rfl j col).2 rfl rfl rfl⟩
  rintro ⟨h,eq⟩ p hp x hx e i hi
  refine ⟨h _ hp _ hx e i hi,?_⟩
  intro ep ek ei
  rw [ep,ek,ei,eq]

end Obligations.Audit.BookCell
