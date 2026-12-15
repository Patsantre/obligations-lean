import Audit.BookExtentsTests
import Obligations.PerformanceDocuments
namespace Obligations.Audit.BookPaper
open Discharge

def residual (a : ProofAccount) (rebutted : Nat) :=
  a.unexcluded + min rebutted a.contested

theorem attainable (a : ProofAccount) (n : Nat) :
    (∃ r, r ≤ a.contested ∧ residual a r = n) ↔
      a.unexcluded ≤ n ∧ n ≤ a.recordedBalance - (a.presumedExtinguished - a.contested) := by
  have := a.partition
  unfold residual
  constructor
  · rintro ⟨r,_,_⟩; omega
  · intro h; exact ⟨n-a.unexcluded,by omega,by omega⟩

def account (free firm disputed : Nat) : ProofAccount :=
  ⟨firm+disputed+free,firm+disputed,free,disputed,rfl,by omega⟩

end Obligations.Audit.BookPaper
