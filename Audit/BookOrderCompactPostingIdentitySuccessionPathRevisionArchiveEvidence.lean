import Audit.BookOrderCompactPostingIdentitySuccessionPathRevisionArchiveHistory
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
variable (old new : Snapshot P) (kind : DebtId → ClaimTransfer.Character) (docs : List (Deed P))

variable (z : Snapshot P)
def spans := (obligations z).bind fun c =>
  let f := groupFor kind docs c
  (visible z.input.seen f).map (area f)

def expanded := expandedBook z (spans kind docs z)

def unspentAt (a : State) :=
  ∀ d ∈ docs, observed z d → ∀ i, inside (scope d) i → ¬a (key d) (date d) i

theorem protectedArea (r : Setoff.Result P) (a : State) (f : File P)
    (ok : supportedFile r z.input.seen f) (d : Deed P) (m : d ∈ visible z.input.seen f)
    (t : accountsFor r a (area f d)) (i : Nat) (u : inside (scope d) i) :
    ¬a (code f.source.target) (date d) i := by
  obtain ⟨⟨b,v⟩,k⟩ := ok
  have e := (run_exact ..).mp ((recover ..).mpr v)
  have w : d ∈ visible z.input.seen (chronological f) := by
    rw [visible_sorted,mem_sort]
    exact m
  have size : segment (area f d) (area f d).size = scope d := extent _ _ _ _ e d w
  obtain ⟨_,n,run,eq⟩ := t
  rw [size] at run eq
  have openD := k d m
  change unallocated r f.source.target d = .ok n at run
  rw [openAt,run] at openD
  have same := Except.ok.inj openD
  have zero : amount a (code f.source.target) (date d) (scope d) = 0 := by
    change amount a (code f.source.target) (date d) (scope d) + n =
      (scope d).hi - (scope d).lo at eq
    omega
  have clear : amount a (code f.source.target) (date d)
      (segment (area f d) (area f d).size) = 0 := by rw [size]; exact zero
  apply no_unit _ _ _ _ _ clear i u.1
  simp only [area]
  have := u.2
  omega

theorem protectedAll (reg : Register P) (qs : List (Demand P)) (x : List (Span P))
    (a : State) (ps : List (Pair P)) (h : histories kind docs z)
    (tr : traced (book (includeAreas reg (expanded kind docs z) qs) qs x) a ps) :
    unspentAt docs z a := by
  obtain ⟨r,k,all⟩ := h
  obtain ⟨s,w,_,_,proof,_⟩ := tr
  change resultOf z = .ok s at w
  rw [k] at w
  cases w
  rintro d m ⟨dateOk,c,u,e⟩ i insideD
  let f := groupFor kind docs c
  have p : d ∈ visible z.input.seen f := List.mem_filter.mpr
    ⟨(grouped ..).mpr ⟨m,e.symm⟩,by simp [dateOk]⟩
  have mem : area f d ∈ spans kind docs z :=
    (Consistency.Composition.member_bind ..).mpr ⟨c,u,List.mem_map_of_mem _ p⟩
  rw [← e]
  apply protectedArea z r a f (all c u) d p _ i insideD
  exact proof _ (List.mem_append_of_mem_left _ (List.mem_append_of_mem_right _
    (List.mem_append_of_mem_right _ (List.mem_append_of_mem_left _ mem))))

end Archive
end Revision
end Path
end Succession
end IdentityCheck
end Posting
end History
end Obligations.Audit.FiniteConsistency
