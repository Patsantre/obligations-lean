import Audit.BookOrderCompactDates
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

variable (watch : Q → Entry J) (docs : J → List (Voucher P))
local notation "observationsOf" => fun j => answer (docs j)

theorem dated_iff :
    (∃ dates, faithful watch docs (recorded dates)) ↔ ∀ q r, respects watch observationsOf q r := by
  rw [← common_iff]
  constructor
  · rintro ⟨ds,h⟩
    exact ⟨_,dated ds,(faithful_iff ..).mp h⟩
  rintro ⟨a,inc,h⟩
  obtain ⟨ds,rfl⟩ := dates_exist a inc
  exact ⟨ds,(faithful_iff ..).mpr h⟩

theorem fixed_iff (ok : ∀ q r, respects watch observationsOf q r) :
    (∀ a b, faithful watch docs (recorded a) → faithful watch docs (recorded b) → a = b) ↔
      lower watch observationsOf = upper watch observationsOf := by
  constructor
  · intro h
    obtain ⟨l,e⟩ := dates_exist _ (lowerInc watch observationsOf)
    obtain ⟨u,k⟩ := dates_exist _ (upperInc watch observationsOf)
    obtain ⟨a,b⟩ := extremal watch observationsOf ok
    rw [← e] at a
    rw [← k] at b
    have same := h l u ((faithful_iff ..).mpr a) ((faithful_iff ..).mpr b)
    exact e.symm.trans ((congrArg recorded same).trans k)
  intro eq a b p q
  apply dates_unique
  funext d t i
  have x := sandwich watch observationsOf _ (dated a) ((faithful_iff ..).mp p) d t i
  have y := sandwich watch observationsOf _ (dated b) ((faithful_iff ..).mp q) d t i
  rw [eq] at x y
  exact propext ⟨fun h => y.1 (x.2 h),fun h => x.1 (y.2 h)⟩

variable {R : Type} (eqs : R → Equation J) (files : J → Dossier P B)
abbrev Task (Q R : Type) := (Q × Q) ⊕ R
def inputs : Task Q R → List J
  | .inl p => ends watch p
  | .inr r => depends (eqs r)

def test : Task Q R → (J → Amounts) → Bool
  | .inl p => testPair watch p
  | .inr r => check (eqs r)

theorem locality : supported (fun q g => test watch eqs q g = true) (inputs watch eqs) := by
  intro q
  cases q with
  | inl p =>
    simp only [test,inputs,testPair_exact]
    exact localLinks watch p
  | inr r => exact check_local (eqs r)

def network :=
  ∃ vs : J → List (Voucher P), (∀ j, realizations (files j) (vs j)) ∧
    (∃ dates, faithful watch vs (recorded dates)) ∧
    ∀ r, check (eqs r) (fun j => answer (vs j)) = true

theorem network105 [DecidableEq J] :
    network watch eqs files ↔
      ∀ ids qs, inspect files (inputs watch eqs) (test watch eqs) ids qs = true := by
  rw [← all105 _ _ _ (locality watch eqs)]
  constructor
  · rintro ⟨vs,k,h,g⟩
    refine ⟨vs,k,?_⟩
    rintro (p|r)
    · exact (testPair_exact ..).mpr ((dated_iff ..).mp h p.1 p.2)
    exact g r
  rintro ⟨vs,k,h⟩
  exact ⟨vs,k,(dated_iff ..).mpr (fun q r =>
    (testPair_exact watch (q,r) (fun j => answer (vs j))).mp (h (.inl (q,r)))),fun r => h (.inr r)⟩

end History
end Obligations.Audit.FiniteConsistency
