import Audit.BookOrderCompactPostingIdentitySuccessionPathRevisionArchiveGapBundleMissingCause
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

variable (kind : DebtId → ClaimTransfer.Character) (seen : Moment)
    (q p : Demand P) (who : Side) (i : Nat)

def relevant (d : Deed P) :=
  key d = address q ∧ side d = who ∧ q.span.cut.before (date d) = true ∧
  p.span.cut.before (date d) = false ∧ inside (scope d) i ∧
  ∃ s, proven seen (kind (address q)) d s ∧ agreesAt who s.next p.roles

def checkDeed (d : Deed P) :=
  decide (key d = address q ∧ side d = who ∧ q.span.cut.before (date d) = true ∧
    p.span.cut.before (date d) = false ∧ inside (scope d) i) &&
    match readDeed seen (kind (address q)) d with
    | .error _ => false
    | .ok s => decide (agreesAt who s.next p.roles)

theorem check_exact (d : Deed P) :
    checkDeed kind seen q p who i d = true ↔ relevant kind seen q p who i d := by
  cases h : readDeed seen (kind (address q)) d <;>
    simp [relevant,checkDeed,← read_exact,h,and_assoc]

def discrepancy (xs : List (Demand P)) :=
  q ∈ xs ∧ p ∈ xs ∧ address p = address q ∧ p.span.cut.before q.span.cut = false ∧
    within q i ∧ within p i ∧ ¬agreesAt who q.roles p.roles

theorem required (docs : List (Deed P)) (reg : Register P) (z : Snapshot P)
    (xs : List (Demand P))
    (link : ∀ c ∈ obligations z, reg (code c.target) = some (.sequence (groupFor kind docs c)))
    (v : validBook (normalize reg) z xs) (diff : discrepancy q p who i xs) :
    ∃ d ∈ docs, relevant kind z.input.seen q p who i d := by
  obtain ⟨u,w,id,le,l,r,ne⟩ := diff
  obtain ⟨t,_,ok⟩ := v
  obtain ⟨_,frame,_,_,m,e,_⟩ := (ok q u).1
  have file := link _ m
  rw [e] at file
  change reg (address q) = some (.sequence (groupFor kind docs frame.source)) at file
  obtain ⟨_,_,_,_,_,_,⟨a,h,k⟩,_⟩ := (normalized_exact reg z t q _ file).mp (ok q u)
  obtain ⟨_,_,_,_,_,_,⟨b,g,j⟩,_⟩ := (normalized_exact reg z t p _ (id.symm ▸ file)).mp (ok p w)
  have changeAt : ¬agreesAt who (a i).current (b i).current := by
    have x : (a i).current = q.roles := Option.some.inj (k i l)
    have y : (b i).current = p.roles := Option.some.inj (j i r)
    rw [x,y]
    exact ne
  have path := ((extendHistory _ _ _ _ le a b h).mp g).2
  obtain ⟨d,v,sideD,insideD,s,proof,eq⟩ := cause _ _ _ _ _ _ path who i changeAt
  simp only [interval,List.mem_filter,mem_sort,during,Bool.and_eq_true,active,Bool.not_eq_true] at v
  obtain ⟨inDocs,keyD⟩ := (grouped ..).mp v.1
  have y : (b i).current = p.roles := Option.some.inj (j i r)
  rw [y] at eq
  have keyQ : key d = address q := keyD.trans (congrArg code e)
  change proven z.input.seen (kind (code frame.source.target)) d s at proof
  rw [e] at proof
  exact ⟨d,inDocs,keyQ,sideD,v.2.1,by simpa using v.2.2,insideD,s,proof,eq⟩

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
