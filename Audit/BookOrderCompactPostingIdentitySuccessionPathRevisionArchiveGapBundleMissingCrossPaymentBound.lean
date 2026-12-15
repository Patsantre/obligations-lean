import Audit.BookOrderCompactPostingIdentitySuccessionPathRevisionArchiveGapBundleMissingCrossPaymentPairs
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

def endpoints (xs : List (I × I)) := xs.map Prod.fst ++ xs.map Prod.snd

theorem liftPairs (cj : ∀ j, j ∈ js) (cq : ∀ q, q ∈ qs) (ce : ∀ i, i ∈ es)
    (xs : List (I × I))
    (ok : possibleSlice files watch eqs js qs es cs key (start :: endpoints xs)) :
    ∃ p ∈ candidatesFor files watch eqs js qs es cs start,
      ∀ x ∈ xs, fitsTwo files watch eqs js qs es cs key p x := by
  obtain ⟨f,u,_,vs,a,b,t,g⟩ := ok
  have name := (Packet.bindings105 files watch eqs js qs es (cs start) cj cq ce f).mpr
    (u ⟨start,.head _⟩)
  obtain ⟨w,m,h⟩ := FiniteConsistency.complete (fun j => outcomes (files j)) (fun _ _ _ => 0)
    js (fun j => answer (vs j)) (fun j _ => (outcomes_exact ..).mpr ⟨_,a j,rfl⟩)
  have e : (fun j => answer (vs j)) = w := funext fun j => h j (cj j)
  refine ⟨(f,w),(Consistency.Composition.member_bind ..).mpr
    ⟨f,name,List.mem_map.mpr ⟨w,m,rfl⟩⟩,?_⟩
  intro x r
  let i : {i // i ∈ start :: endpoints xs} :=
    ⟨x.1,.tail _ (List.mem_append_of_mem_left _ (List.mem_map_of_mem Prod.fst r))⟩
  let j : {i // i ∈ start :: endpoints xs} :=
    ⟨x.2,.tail _ (List.mem_append_of_mem_right _ (List.mem_map_of_mem Prod.snd r))⟩
  refine ⟨u i,vs,a,b,e,?_⟩
  intro l n same
  refine ⟨t (key (x.1,l)),⟨(g i l).1,?_⟩,?_⟩
  · exact ((cs x.1).paymentRows _ _ _ _ _ _ _ (u i) l _).mpr (g i l).2
  rw [same]
  exact ⟨(g j n).1,((cs x.2).paymentRows _ _ _ _ _ _ _ (u j) n _).mpr (g j n).2⟩

def paymentLimit := max 2 (2 * (candidatesFor files watch eqs js qs es cs start).length + 1)

theorem paymentCompact (cj : ∀ j, j ∈ js) (cq : ∀ q, q ∈ qs) (ce : ∀ i, i ∈ es) :
    (∃ f, unified files watch eqs js qs es cs key f) ↔
      ∀ xs : List I, xs ≠ [] → xs.length ≤ paymentLimit files watch eqs js qs es cs start →
        possibleSlice files watch eqs js qs es cs key xs := by
  constructor
  · rintro ⟨f,h⟩ xs _ _
    exact restrictUnified _ _ _ _ _ _ _ xs key f h
  intro test
  have table : ∃ table, exactRecord (books cs) table := by
    apply (allRecorded cs).mpr
    intro i j
    obtain ⟨_,_,u,_⟩ := test [i,j] (by simp) (Nat.le_max_left _ _)
    exact (RecordBook.uniform_exact _ _ (sides_all _ (members_all [i,j]))).mpr u
  have small (xs : List (I × I))
      (k : xs.length ≤ (candidatesFor files watch eqs js qs es cs start).length) :=
    liftPairs files watch eqs js qs es cs start key cj cq ce xs
      (test (start :: endpoints xs) (by simp) (by
        unfold paymentLimit
        apply Nat.le_trans _ (Nat.le_max_right _ _)
        simp only [endpoints,List.length_cons,List.length_append,List.length_map]
        omega))
  obtain ⟨p,_,good⟩ := boundedTest _ (fitsTwo files watch eqs js qs es cs key) small
  exact ⟨p.1,fromPairs _ _ _ _ _ _ _ _ p good table start⟩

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
