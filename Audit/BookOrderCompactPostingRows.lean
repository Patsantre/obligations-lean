import Audit.BookOrderCompactRefundResult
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

abbrev Row (P : Type) := Discharge.Record String P

structure Pair (P : Type) where
  item : Setoff.Match
  active : Discharge.Target String P
  passive : Discharge.Target String P
  key : String
  known : Moment
  deriving DecidableEq

def left (p : Pair P) : Row P :=
  ⟨p.active,p.key,p.item.effective,.part p.item.activePart,.decided true p.known,
    .setoff p.item.declaration⟩
def right (p : Pair P) : Row P :=
  ⟨p.passive,p.key,p.item.effective,.part p.item.passivePart,.decided true p.known,
    .setoff p.item.declaration⟩

def rowsOf (base : List (Row P)) : List (Pair P) → List (Row P)
  | [] => base
  | p :: ps => left p :: right p :: rowsOf base ps

def linked (p : Pair P) := p.item.passiveRef = (p.passive.contract,p.passive.duty)

def extract : List Setoff.Match → List (Row P) → List (Pair P)
  | m :: ms, a :: b :: xs =>
    match a.happened with
    | .decided true t => ⟨m,a.target,b.target,a.id,t⟩ :: extract ms xs
    | _ => []
  | _, _ => []

theorem readRows {base rows : List (Row P)} {ms : List Setoff.Match}
    (ok : Setoff.PairedRecords base rows ms) :
    rowsOf base (extract ms rows) = rows ∧
    (extract ms rows).map Pair.item = ms ∧ ∀ p ∈ extract ms rows, linked p := by
  induction ok with
  | initial => exact ⟨rfl,rfl,by simp [extract]⟩
  | post prior m a b key known target ih =>
    simp only [extract,rowsOf,List.map_cons,ih.1,ih.2.1]
    exact ⟨rfl,trivial,by
      intro p h
      rcases List.mem_cons.mp h with rfl|e
      · exact target
      exact ih.2.2 _ e⟩

theorem writeRows (base : List (Row P)) (ps : List (Pair P))
    (ok : ∀ p ∈ ps, linked p) : Setoff.PairedRecords base (rowsOf base ps) (ps.map Pair.item) := by
  induction ps with
  | nil => exact .initial
  | cons p ps ih =>
    exact .post (ih (fun q m => ok q (.tail _ m))) _ _ _ _ _ (ok p (.head _))

theorem inverse (base : List (Row P)) (ps : List (Pair P)) :
    extract (ps.map Pair.item) (rowsOf base ps) = ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons,rowsOf,left,right,extract,ih]

end Posting
end History
end Obligations.Audit.FiniteConsistency
