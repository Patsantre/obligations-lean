import Audit.BookOrderCompactPostingIdentitySuccessionPathRevisionArchiveGapBundleMissingCrossForced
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
namespace Revision
namespace Archive
namespace Gap
namespace Bundle
namespace Missing
namespace Cross

namespace Family
open RecordBook
variable (files : J → Dossier P B)
  {R : Type} (watch : Q → FiniteConsistency.Entry J) (eqs : R → Equation J)
variable [DecidableEq J] (js : List J) (qs : List Q) (es : List R)

variable {I : Type} (cs : I → Packet P) (ids : List I) (start : I)
variable [DecidableEq (Source files)]

variable {K : Type} (key : I × Bool → K)

def unified (f : Source files → String) :=
  (∀ i, (cs i).admitted files watch eqs js qs es f) ∧
  (∃ table, exactRecord (books cs) table) ∧ paidTogether files watch eqs js cs key f

def fitsTwo (p : View files) (x : I × I) :=
  (cs x.1).admitted files watch eqs js qs es p.1 ∧
  ∃ vs : J → List (Voucher P), (∀ j, realizations (files j) (vs j)) ∧
    (∀ e, check (eqs e) (fun j => answer (vs j)) = true) ∧
    (fun j => answer (vs j)) = p.2 ∧
    ∀ b c, key (x.1,b) = key (x.2,c) → ∃ a,
      localState files watch js cs p.1 vs (x.1,b) a ∧
      localState files watch js cs p.1 vs (x.2,c) a

theorem changeDocs (f : Source files → String) (v w : J → List (Voucher P))
    (same : (fun j => answer (v j)) = fun j => answer (w j))
    (l : I × Bool) (a : State) (h : localState files watch js cs f v l a) :
    localState files watch js cs f w l a := by
  obtain ⟨⟨⟨c,u,p⟩,m⟩,t⟩ := h
  refine ⟨⟨⟨c,u,?_⟩,m⟩,t⟩
  rw [History.faithful_iff,← same]
  exact (History.faithful_iff ..).mp p

theorem fromPairs (p : View files) (good : ∀ x, fitsTwo files watch eqs js qs es cs key p x)
    (table : ∃ table, exactRecord (books cs) table) (i₀ : I) :
    unified files watch eqs js qs es cs key p.1 := by
  obtain ⟨_,vs,v,e,w,_⟩ := good (i₀,i₀)
  have ok := fun i => (good (i,i)).1
  have pairs : pairStates files watch js cs key p.1 vs := by
    rintro ⟨i,b⟩ ⟨j,c⟩ h
    obtain ⟨_,other,_,_,d,r⟩ := good (i,j)
    obtain ⟨a,u,t⟩ := r b c h
    exact ⟨a,changeDocs _ _ _ _ _ _ _ (d.trans w.symm) _ _ u,
      changeDocs _ _ _ _ _ _ _ (d.trans w.symm) _ _ t⟩
  refine ⟨ok,table,vs,v,e,forced files watch js cs key p.1 vs,?_⟩
  intro i b
  have h := forced_exact _ _ _ _ _ _ _ pairs (i,b)
  exact ⟨h.1,((cs i).paymentRows _ _ _ _ _ _ _ (ok i) b _).mp h.2⟩

def subKey (xs : List I) (l : {i // i ∈ xs} × Bool) := key (l.1.val,l.2)

def possibleSlice (xs : List I) :=
  ∃ f, unified files watch eqs js qs es (subset cs xs) (subKey key xs) f

theorem restrictUnified (f : Source files → String)
    (h : unified files watch eqs js qs es cs key f) :
    possibleSlice files watch eqs js qs es cs key ids := by
  obtain ⟨ok,⟨table,t⟩,vs,v,e,a,g⟩ := h
  refine ⟨f,fun i => ok i.val,?_,vs,v,e,a,fun i b => g i.val b⟩
  apply tableOfUnique
  have lift (x z) (m : emitted (books (subset cs ids)) x z) : table x = some z := by
    obtain ⟨⟨i,b⟩,c,u,r⟩ := m
    exact (t x z).mpr ⟨(i.val,b),c,u,r⟩
  exact fun x y z u r => Option.some.inj ((lift x y u).symm.trans (lift x z r))

end Family
end Cross
end Missing
end Bundle
end Gap
end Archive
end Revision
end Path
end Succession
end IdentityCheck
end Posting
end History
end Obligations.Audit.FiniteConsistency
