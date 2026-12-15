import Audit.BookOrderCompactPostingIdentitySuccessionPathRevisionArchiveGapBundleMissingWindow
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

variable (old new : Snapshot P) (kind : DebtId → ClaimTransfer.Character)
    (seen : Moment) (q p : Demand P) (who : Side) (i : Nat)

def canExplain (row : Row P) :=
  (candidates old new row).any fun chunk => chunk.any (checkDeed kind seen q p who i)

theorem origin (rows : List (Row P)) (batch : Batch P) (d : Deed P)
    (h : batch ∈ Bundle.readings old new rows) (u : d ∈ batch.join)
    (k : relevant kind seen q p who i d) :
    ∃ row ∈ rows, canExplain old new kind seen q p who i row = true ∧
      ∃ chunk ∈ candidates old new row, d ∈ chunk := by
  induction rows generalizing batch with
  | nil =>
    simp [Bundle.readings] at h
    subst batch
    cases u
  | cons row rows ih =>
    rw [Bundle.readings,Consistency.Composition.member_bind] at h
    obtain ⟨chunk,v,w⟩ := h
    obtain ⟨rest,t,rfl⟩ := List.mem_map.mp w
    change d ∈ chunk ++ rest.join at u
    rcases (inUnion ..).mp u with a|a
    · exact ⟨row,.head _,List.any_eq_true.mpr ⟨chunk,v,List.any_eq_true.mpr
        ⟨d,a,(check_exact ..).mpr k⟩⟩,chunk,v,a⟩
    obtain ⟨r,m,g⟩ := ih rest t a
    exact ⟨r,.tail _ m,g⟩

variable (files : J → Dossier P B)
  {R : Type} (watch : Q → FiniteConsistency.Entry J) (eqs : R → Equation J)
variable [DecidableEq J] (js : List J) (qs : List Q) (es : List R)

variable (known extra : List (Row P)) (prior revised : List (Demand P))

theorem need105 (batch : Batch P) (f : Source files → String) (xs : List Adjustment)
    (h : Bundle.solution files watch eqs js qs es old new kind (known ++ extra) prior revised batch f xs)
    (issue : (seen = old.input.seen ∧ discrepancy q p who i prior) ∨
      (seen = new.input.seen ∧ discrepancy q p who i revised))
    (gap : known.any (canExplain old new kind seen q p who i) = false) :
    ∃ row ∈ extra, canExplain old new kind seen q p who i row = true ∧
      ∃ d ∈ batch.join, relevant kind seen q p who i d ∧
        ∃ chunk ∈ candidates old new row, d ∈ chunk := by
  have bound : bounded old new batch.join := fun d m =>
    historyBound _ _ _ _ h.2.1 h.2.2.1 h.2.2.2.1 d m
  have read := (Bundle.readings_exact _ _ _ _ bound).mpr h.1
  obtain ⟨_,_,_,reg,plan,assembledReg,t⟩ := h.2
  obtain ⟨_,_,⟨_,u⟩,⟨_,v⟩,⟨dec,_⟩,_⟩ :=
    ((reconstruct _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp t).2.2
  have hit : ∃ d ∈ batch.join, relevant kind seen q p who i d := by
    rcases issue with ⟨rfl,z⟩|⟨rfl,z⟩
    · exact required kind q p who i _ reg old prior (oldFile _ _ _ _ _ assembledReg) u z
    exact required kind q p who i _ _ new revised (newFile _ _ _ _ _ assembledReg dec) v z
  obtain ⟨d,m,k⟩ := hit
  obtain ⟨row,n,g,b⟩ := origin _ _ _ _ _ _ _ _ _ _ _ read m k
  rcases (inUnion ..).mp n with a|a
  · have eq : known.any (canExplain old new kind seen q p who i) = true :=
      List.any_eq_true.mpr ⟨row,a,g⟩
    rw [gap] at eq
    contradiction
  exact ⟨row,a,g,d,m,k,b⟩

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
