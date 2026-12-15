import Audit.BookOrderCompactPostingIdentityExact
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

def releaseKeys (r : Forgiveness.Release P String) : List (Target P) :=
  r.main :: (r.accessories ++ r.conditionalOnPayment.toList.map Prod.fst ++
    match r.coverage with
    | .wholeFamily => []
    | .named legs => legs.map (·.target)
    | .sum _ m => m.principal :: (m.costs.toList ++ m.interest.toList ++ m.sanction.toList))

def documentKeys : Forgiveness.Document P String → List (Target P)
  | .single r => releaseKeys r
  | .mutual _ r s => releaseKeys r ++ releaseKeys s

def subjects (z : Snapshot P) :=
  let b := z.input.book
  (z.records.map (·.target) ++ z.spans.map (·.target)) ++
    (b.records.map (·.target) ++ b.proofs.map (·.target) ++
    b.pacts.bind (fun p => p.legs.map (·.target)) ++ b.releases.bind documentKeys ++
    z.input.declarations.bind (fun n => [n.active.target,n.passive.target]))

def obligations (z : Snapshot P) : List (Card P) :=
  z.input.book.duties.map fun d => ⟨d.target,d.case.schedule.units⟩

def loanCard (p : Payment P) : Card P :=
  let d := p.entry.opening.loan
  ⟨⟨d.id,p.entry.opening.terms.id,d.debtor,d.creditor⟩,d.principal⟩

variable (files : J → Dossier P B)
def paymentsAt (x : Source files) := ((files x.1).parts x.2).payments.map loanCard
def requested (x : Source files) := ((files x.1).req x.2).debt

def sale (x : Source files) (id : String) : Card P :=
  let b := ((files x.1).req x.2).second
  ⟨⟨b.contract,id,b.buyer,b.seller⟩,b.price⟩

theorem depositKey (x : Source files) (f : Source files → String) :
    code (sale files x (f x)).target = billKey files f x := rfl

variable (old new : Snapshot P) (js : List J)
def catalog :=
  (obligations old ++ obligations new) ++ (sources files js).bind (paymentsAt files)

def references {R : Type} (watch : Q → Entry J) (eqs : R → Equation J)
    (qs : List Q) (es : List R) :=
  (sources files js).map (requested files) ++ qs.map (fun q => (watch q).debt) ++
    es.bind fun i => ((eqs i).lhs.terms ++ (eqs i).rhs.terms).map Entry.debt

end IdentityCheck
end Posting
end History
end Obligations.Audit.FiniteConsistency
