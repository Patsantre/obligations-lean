import Audit.BookOrderCompactPostingIdentitySuccessionSynchronized
import Audit.BookOrderCompactPostingIdentitySuccessionPathUnits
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
namespace Posting
open Refunds
namespace IdentityCheck
namespace Succession
namespace Path
variable (reg : Register P) (z : Snapshot P) (r : Setoff.Result P) (q : Demand P)

variable (f : File P)
def pathFor (i : Nat) (x : Slot P) :=
  trajectory f.source z.input.seen f.character i (initial f.source i) (visible q.span.cut f) x

def complete :=
  (∀ d ∈ f.deeds, stable q.span.cut z.input.seen d) ∧
  (∀ i, ∃ x, pathFor z q f i x ∧ (within q i → x.current = q.roles))

theorem complete_exact : complete z q f ↔
    ∃ a, explains q.span.cut z.input.seen f a ∧ authorized q (byPath f a) := by
  constructor
  · rintro ⟨stableDates,h⟩
    let a := fun i => Classical.choose (h i)
    refine ⟨a,⟨stableDates,(pointwise ..).mpr (fun i => (Classical.choose_spec (h i)).1)⟩,?_⟩
    intro i u
    exact congrArg some ((Classical.choose_spec (h i)).2 u)
  rintro ⟨a,⟨k,v⟩,u⟩
  exact ⟨k,fun i => ⟨a i,(pointwise ..).mp v i,fun m => Option.some.inj (u i m)⟩⟩

theorem supports_exact (file : reg (address q) = some (.sequence f)) :
    supports reg z r q ↔
    z.input.seen.before q.span.cut = false ∧
    f.source ∈ obligations z ∧ f.source.target = q.span.target ∧
    0 < q.span.size ∧ q.span.lo + q.span.size ≤ f.source.face ∧
    live r q = .ok q.span.size ∧ complete z q f ∧
    ∀ d ∈ visible q.span.cut f, openAt r f.source.target d := by
  rw [complete_exact]
  constructor
  · rintro ⟨⟨m,v,h,⟨time,k⟩,c,e,n,b,a,l⟩,g⟩
    rw [file] at h
    cases h
    obtain ⟨x,u,rfl⟩ := k
    exact ⟨time,c,e,n,b,l,⟨x,u,a⟩,g _ file⟩
  rintro ⟨time,c,e,n,b,l,⟨x,u,a⟩,g⟩
  refine ⟨⟨_,_,file,⟨time,x,u,rfl⟩,c,e,n,b,a,l⟩,?_⟩
  intro p h
  rw [file] at h
  cases h
  exact g

end Path
end Succession
end IdentityCheck
end Posting
end History
end Obligations.Audit.FiniteConsistency
