import Audit.BookOrderCompactCoverage
namespace Obligations.Audit.FiniteConsistency
open BookFill BookFill.Sales BookFill.Sales.Timed BookFill.Sales.Timed.OrderAudit
open Timeline Timeline.Slices Timeline.Slices.Vouchers
open FromForm FromForm.Common FromForm.Common.Union.Calendar
open FromForm.Common.Union.Calendar.Court FromForm.Common.Union.Calendar.Court.Recovered

variable {P B J Q : Type} [DecidableEq P] [DecidableEq B]
open Surety (Moment)
open Subsidiary (Portion)
open PortionPartitionConsistency
namespace History

variable (watch : Q → Entry J) (docs : J → List (Voucher P)) (a : State)

def faithful := ∀ q, ∀ p : Portion, (∀ i, p.lo ≤ i → i < p.hi → seen watch q i) →
    amount a (watch q).debt (watch q).time p =
    answer (docs (watch q).file) (watch q).debt (watch q).time p

theorem faithful_iff : faithful watch docs a ↔ matchesState watch (fun j => answer (docs j)) a := by
  constructor
  · intro h q i m
    have e := h q ⟨i,i+1⟩ (by
      intro j lo hi
      change i ≤ j at lo
      change j < i+1 at hi
      have k : j = i := by omega
      exact k.symm ▸ m)
    simp only [paid]
    rw [← e]
    unfold amount
    simp only [show i+1-i=1 by omega,unitSum,Nat.add_zero,Nat.zero_add]
    split <;> simp_all
  exact amount_exact watch docs a

variable (files : J → Dossier P B)
def shared := ∃ vs : J → List (Voucher P), (∀ j, realizations (files j) (vs j)) ∧
  ∃ state, increasing state ∧ faithful watch vs state

def links (pair : Q × Q) (f : J → Amounts) := respects watch f pair.1 pair.2
def ends (pair : Q × Q) := [(watch pair.1).file,(watch pair.2).file]

theorem localLinks : supported (links watch) (ends watch) := by
  intro p f g e
  have l := e _ (.head _)
  have r := e _ (.tail _ (.head _))
  simp only [links,respects,paid,l,r]
  exact id

theorem shared_iff : shared watch files ↔ unified files (links watch) := by
  simp only [shared,faithful_iff,common_iff,unified,links]
  constructor
  · rintro ⟨vs,k,h⟩
    exact ⟨vs,k,fun p => h p.1 p.2⟩
  rintro ⟨vs,k,h⟩
  exact ⟨vs,k,fun q r => h (q,r)⟩

theorem shared105 : shared watch files ↔
    ∀ ids qs, localBooks files (links watch) (ends watch) ids qs := by
  rw [shared_iff,global105 _ _ _ (localLinks watch)]

end History
end Obligations.Audit.FiniteConsistency
