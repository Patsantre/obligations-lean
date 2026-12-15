import Audit.BookOrderCompactPostingIdentitySuccessionPathRevisionArchiveGapBundleMissingCrossFast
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


structure Packet (P : Type) where
  old : Snapshot P
  new : Snapshot P
  kind : DebtId → ClaimTransfer.Character
  docs : List (Deed P)
  prior : List (Demand P)
  revised : List (Demand P)

namespace Packet
variable (c : Packet P)
def edition := pair c.old c.new c.kind c.docs c.prior c.revised
def reg := registry c.old c.new c.kind c.docs
def baseBook (b : Bool) := expanded c.kind c.docs (if b then c.new else c.old)
def demands (b : Bool) := if b then c.revised else c.prior
def index (b : Bool) :=
  if b then normalize (update c.reg (detect (c.baseBook false) (c.baseBook true))) else normalize c.reg

def frame (b : Bool) :=
  let z := includeAreas (c.index b) (c.baseBook b) (c.demands b)
  match stage (c.index b) z (c.demands b) with
  | .ok (some spans) => book z (c.demands b) spans
  | _ => z

def areas :=
  match resultOf (c.frame false),resultOf (c.frame true) with
  | .ok r,.ok s => overlapParts r s
  | _,_ => []

def rows (b : Bool) :=
  match compileSnapshot (extend (c.frame b) c.areas) with
  | .ok (true,x) => x
  | _ => []

variable (files : J → Dossier P B)
  {R : Type} (watch : Q → FiniteConsistency.Entry J) (eqs : R → Equation J)
variable [DecidableEq J] (js : List J) (qs : List Q) (es : List R)

variable (f : Source files → String)
def admitted := ∃ xs, complete files watch eqs js qs es c.old c.new c.kind c.docs c.prior c.revised f xs

theorem prepared (ok : c.admitted files watch eqs js qs es f) :
    ∃ xs, explained files watch eqs js (c.frame false) (c.frame true) f xs := by
  obtain ⟨xs,_,_,_,reg,plan,h,t⟩ := ok
  have eq : reg = c.reg := ((assembled_exact ..).mp h).2
  subst reg
  obtain ⟨x,y,u,v,_,proof⟩ := ((reconstruct _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp t).2.2
  have p := (stage_exact ..).mpr u
  have q := (stage_exact ..).mpr v
  refine ⟨xs,?_⟩
  simp only [frame,index,demands,baseBook,Bool.false_eq_true,if_false,if_true,p,q]
  exact proof

theorem history (ok : c.admitted files watch eqs js qs es f) (b : Bool)
    (vs : J → List (Voucher P)) :
    fixed files f watch js vs (c.rows b) ↔ inHistory files f watch js (c.frame b) vs c.areas := by
  obtain ⟨_,r,s,hr,hs,_,_,_,docs,_,_,left,right⟩ := c.prepared _ _ _ _ _ _ _ ok
  have ar : c.areas = overlapParts r s := by simp [areas,hr,hs]
  have sub : ∀ t, resultOf (c.frame b) = .ok t → ∀ p ∈ pairs t, p ∈ c.areas := by
    rw [ar]
    intro t e
    cases b
    · cases Except.ok.inj (hr.symm.trans e)
      exact fun _ h => List.mem_append_of_mem_left _ h
    cases Except.ok.inj (hs.symm.trans e)
    exact fun _ h => List.mem_append_of_mem_right _ h
  have first : inHistory files f watch js (c.frame b) docs c.areas := by
    rw [ar]
    cases b
    · exact left
    exact right
  obtain ⟨a,_,t⟩ := first
  obtain ⟨ss,e,_⟩ := (snapshot_exact _ _).mpr ((extended_exact _ _ _ sub).mpr t)
  simp only [rows,e,fixed,inHistory]
  apply exists_congr
  intro u
  apply and_congr_right
  intro _
  rw [← extended_exact _ _ _ sub,← snapshot_exact,e]
  simp
end Packet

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
