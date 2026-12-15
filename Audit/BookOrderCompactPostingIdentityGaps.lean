import Audit.BookOrderCompactPostingIdentityReason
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

variable (cs : List (Card P)) (ts : List (Target P)) (ds : List DebtId)

def identified := ∀ t ∈ ts, ∃ c ∈ cs, c.target = t

theorem index_conditions : checkIndex cs ts ds = true ↔
    unambiguous cs ∧ complete cs (ts.map code ++ ds) ∧ identified cs ts := by
  constructor
  · intro h
    have v := (index_exact ..).mp h
    have a : identified cs ts := by
      intro t m
      obtain ⟨c,k,e⟩ := v.2.1 t m
      exact ⟨c,(found _ _ _ k).1,e⟩
    refine ⟨(singleCards _).mp ((index_exact ..).mpr ⟨v.1,by simp,by simp,v.2.2.2⟩),?_,a⟩
    intro d m
    rcases splitMem _ _ m with u|u
    · obtain ⟨t,k,rfl⟩ := List.mem_map.mp u
      obtain ⟨c,n,rfl⟩ := a t k
      exact ⟨c,n,rfl⟩
    have k := v.2.2.1 d u
    cases e : lookup cs d with
    | none => rw [e] at k; contradiction
    | some c => exact ⟨c,found _ _ _ e⟩
  rintro ⟨u,w,a⟩
  have v := (index_exact ..).mp ((allFound ..).mpr ⟨u,w⟩)
  refine (index_exact ..).mpr ⟨v.1,?_,fun d m => v.2.2.1 d (List.mem_append_of_mem_right _ m),found cs⟩
  intro t m
  obtain ⟨c,n,rfl⟩ := a t m
  exact ⟨c,v.1 c n,rfl⟩

def reason : Option Gap → Prop
  | some .collision => ¬unambiguous cs
  | some .missing => unambiguous cs ∧ ¬complete cs (ts.map code ++ ds)
  | some .disagreement => unambiguous cs ∧ complete cs (ts.map code ++ ds) ∧ ¬identified cs ts
  | none => ∃ f, faithful cs ts ds f

theorem reason_exact : reason cs ts ds (diagnoseIndex cs ts ds) := by
  unfold diagnoseIndex
  split
  · next h => simpa [reason,← singleCards] using h
  next h =>
    have u := (singleCards cs).mp (by simpa using h)
    split
    · next k =>
        refine ⟨u,fun w => ?_⟩
        rw [(allFound ..).mpr ⟨u,w⟩] at k
        contradiction
    next k =>
      have w := (allFound cs (ts.map code ++ ds)).mp (by simpa using k)
      split
      · next e =>
          refine ⟨u,w.2,fun a => ?_⟩
          rw [(index_conditions ..).mpr ⟨u,w.2,a⟩] at e
          contradiction
      next e => exact (exists_index ..).mp (by simpa using e)

end IdentityCheck
end Posting
end History
end Obligations.Audit.FiniteConsistency
