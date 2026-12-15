import Audit.BookOrderCompactPostingIdentitySuccessionPathLink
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

def area (f : File P) (d : Deed P) : Span P :=
  ⟨f.source.target,date d,(scope d).lo,(scope d).hi - (scope d).lo⟩

theorem extent (f : File P) (c : Moment) (a : Layout P) (seen : Moment)
    (h : explains c seen f a) (d : Deed P) (m : d ∈ visible c f) :
    segment (area f d) (area f d).size = scope d := by
  have pos (ds : List (Deed P)) (x y : Layout P) (v : Valid f.source seen f.character x ds y)
      (w : d ∈ ds) : (scope d).lo < (scope d).hi := by
    induction v with
    | done => contradiction
    | @step _ _ _ _ s p k _ ih =>
      rcases List.mem_cons.mp w with rfl|e
      · rw [← (recorded _ _ _ _ p).2]
        exact k.2.1
      exact ih e
  have k := pos _ _ _ h.2 m
  have e : (scope d).lo + ((scope d).hi - (scope d).lo) = (scope d).hi := by omega
  simp [area,segment,e]

def areas :=
  match reg (address q) with
  | some (.sequence f) => (visible q.span.cut f).map (area f)
  | _ => []

def includeAreas (xs : List (Demand P)) := expandedBook z (xs.bind (areas reg))

def backed (xs : List (Demand P)) (a : State) :=
  ∀ x ∈ xs, ∀ f, reg (address x) = some (.sequence f) →
    ∀ d ∈ visible x.span.cut f, ∀ i, inside (scope d) i →
      ¬a (code f.source.target) (date d) i

theorem backing (xs : List (Demand P)) (a : State)
    (ok : ∀ x ∈ xs, supports reg z r x)
    (all : ∀ s ∈ xs.bind (areas reg), accountsFor r a s) : backed reg xs a := by
  intro x m f h d k i u
  have aux := (supports_exact _ _ _ _ _ h).mp (ok x m)
  obtain ⟨_,_,_,_,_,_,w,b⟩ := aux
  obtain ⟨l,e,_⟩ := (complete_exact ..).mp w
  have member : area f d ∈ xs.bind (areas reg) :=
    (Consistency.Composition.member_bind ..).mpr
      ⟨x,m,by rw [areas,h]; exact List.mem_map_of_mem _ k⟩
  obtain ⟨_,n,run,eq⟩ := all _ member
  have openD := b d k
  rw [extent f _ _ _ e d k] at run
  change unallocated r f.source.target d = .ok n at run
  rw [openAt,run] at openD
  have same := Except.ok.inj openD
  have zero : amount a (code f.source.target) (date d) (segment (area f d) (area f d).size) = 0 := by
    change amount a (code f.source.target) (date d) (segment (area f d) (area f d).size) + n =
      (scope d).hi - (scope d).lo at eq
    omega
  apply no_unit _ _ _ _ _ zero i u.1
  simp only [area]
  have := u.2
  omega

end Path
end Succession
end IdentityCheck
end Posting
end History
end Obligations.Audit.FiniteConsistency
