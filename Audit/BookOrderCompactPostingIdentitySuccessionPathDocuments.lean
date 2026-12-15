import Audit.BookOrderCompactPostingIdentitySuccessionPathStep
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

inductive Liability where
  | solidary | subsidiary
  deriving DecidableEq

structure JointSale (P : Type) where
  contract : String
  mode : Liability
  original : ClaimTransfer.Proposal String P
  incoming : ClaimTransfer.Proposal String P
  terms : ClaimTransfer.Terms
  part : Portion

inductive Seat where
  | first | second
  deriving DecidableEq

structure Change (P : Type) where
  mode : Liability
  seat : Seat
  retained : P

def Change.pair (j : Change P) (person : P) : Debtors P :=
  match j.mode, j.seat with
  | .solidary, .first => .solidary person j.retained
  | .solidary, .second => .solidary j.retained person
  | .subsidiary, .first => .subsidiary person j.retained
  | .subsidiary, .second => .subsidiary j.retained person

inductive Deed (P : Type) where
  | assign (contract : String) (p : ClaimTransfer.Proposal String P)
      (terms : ClaimTransfer.Terms) (scope : Portion)
  | assume (a : DebtAssumption.Agreement String P) (facts : DebtAssumption.Facts String P)
      (date : Moment) (scope : Portion)
  | jointSale (sale : JointSale P)
  | substitute (change : Change P) (a : DebtAssumption.Agreement String P)
      (facts : DebtAssumption.Facts String P) (date : Moment) (scope : Portion)

structure File (P : Type) where
  source : Card P
  character : ClaimTransfer.Character := .ordinary
  deeds : List (Deed P)

def date : Deed P → Moment
  | .assign _ p _ _ => p.move.effective
  | .jointSale j => j.original.move.effective
  | .assume _ _ t _ | .substitute _ _ _ t _ => t

def scope : Deed P → Portion
  | .jointSale j => j.part
  | .assign _ _ _ x | .assume _ _ _ x | .substitute _ _ _ _ x => x

def transfer (k : String) (p : ClaimTransfer.Proposal String P) (x : Portion) : Step P :=
  let m := p.move
  ⟨(k,m.right),x,m.effective,m.effective,⟨.sole m.debtor,m.fromParty⟩,⟨.sole m.debtor,m.toParty⟩⟩

def replace (a : DebtAssumption.Agreement String P) (signed t : Moment) (x : Portion)
    (mode : DebtAssumption.Mode) : Step P :=
  let r := a.ref
  let next := match mode with
    | .originalOnly => Debtors.sole r.original
    | .replacement => .sole r.incoming
    | .solidary => .solidary r.original r.incoming
    | .subsidiary => .subsidiary r.original r.incoming
  ⟨(r.contract,r.debt),x,signed,t,⟨.sole r.original,r.creditor⟩,⟨next,r.creditor⟩⟩

inductive Failure where
  | assignment (why : ClaimTransfer.Issue)
  | noTitle (why : ClaimTransfer.Finding)
  | merger
  | assumption (why : DebtAssumption.Problem)
  | noTransfer (why : DebtAssumption.Finding)
  | dateMismatch
  | wrongPosition
  | unsupportedEdition
  | inconsistentSale
  | notReplacement
  | conflictingParty

def claim (ch : ClaimTransfer.Character) (p : ClaimTransfer.Proposal String P) (x : Portion) :
    ClaimTransfer.Claim String P Unit :=
  ⟨p.move.right,p.move.debtor,p.move.fromParty,(),x.hi-x.lo,true,ch⟩

def readTitle (ch : ClaimTransfer.Character) (k : String) (p : ClaimTransfer.Proposal String P)
    (t : ClaimTransfer.Terms) (x : Portion) : Except Failure (Step P) :=
  if t.edition ≠ .book2016 then .error .unsupportedEdition
  else if p.move.toParty = p.move.debtor then .error .merger
  else match p.atTime (claim ch p x) t p.move.effective with
    | .error e => .error (.assignment e)
    | .ok finding => if finding.passes then .ok (transfer k p x) else .error (.noTitle finding)

theorem title_exact (ch : ClaimTransfer.Character) (k : String) (p : ClaimTransfer.Proposal String P)
    (t : ClaimTransfer.Terms) (x : Portion) (s : Step P) :
    readTitle ch k p t x = .ok s ↔ t.edition = .book2016 ∧ p.move.toParty ≠ p.move.debtor ∧
      ∃ finding, p.atTime (claim ch p x) t p.move.effective = .ok finding ∧
        finding.passes = true ∧ transfer k p x = s := by
  unfold readTitle
  split
  · next h => simp [h]
  split
  · next h => simp [h]
  cases _h : p.atTime (claim ch p x) t p.move.effective with
  | error e => simp
  | ok f => cases e : f.passes <;> simp_all

namespace JointSale
variable (j : JointSale P) (ch : ClaimTransfer.Character)
def aligned :=
  j.original.id = j.incoming.id ∧ j.original.route = j.incoming.route ∧
  j.original.move.right = j.incoming.move.right ∧
  j.original.move.fromParty = j.incoming.move.fromParty ∧
  j.original.move.toParty = j.incoming.move.toParty ∧
  j.original.move.effective = j.incoming.move.effective ∧
  j.original.move.debtor ≠ j.incoming.move.debtor

instance : Decidable j.aligned := by unfold aligned; infer_instance

def parties : Debtors P :=
  match j.mode with
  | .solidary => .solidary j.original.move.debtor j.incoming.move.debtor
  | .subsidiary => .subsidiary j.original.move.debtor j.incoming.move.debtor

def step : Step P :=
  let m := j.original.move
  ⟨(j.contract,m.right),j.part,m.effective,m.effective,
    ⟨j.parties,m.fromParty⟩,⟨j.parties,m.toParty⟩⟩

def title (p : ClaimTransfer.Proposal String P) :=
  j.terms.edition = ClaimTransfer.Edition.book2016 ∧ p.move.toParty ≠ p.move.debtor ∧
    ∃ finding : ClaimTransfer.Finding,
      p.atTime (claim ch p j.part) j.terms p.move.effective = .ok finding ∧ finding.passes = true

theorem hasTitle (p : ClaimTransfer.Proposal String P) :
    (∃ s, readTitle ch j.contract p j.terms j.part = .ok s) ↔ j.title ch p := by
  simp only [title_exact,title]
  constructor
  · rintro ⟨_,e,n,f,h,k,_⟩
    exact ⟨e,n,f,h,k⟩
  rintro ⟨e,n,f,h,k⟩
  exact ⟨_,e,n,f,h,k,rfl⟩

def read : Except Failure (Step P) := do
  if ¬ j.aligned then throw .inconsistentSale
  let _ ← readTitle ch j.contract j.original j.terms j.part
  let _ ← readTitle ch j.contract j.incoming j.terms j.part
  return j.step

def justified (s : Step P) :=
  j.aligned ∧ j.title ch j.original ∧ j.title ch j.incoming ∧ j.step = s

theorem exactRead (s : Step P) : j.read ch = .ok s ↔ j.justified ch s := by
  rw [justified,← hasTitle,← hasTitle]
  by_cases a : j.aligned
  · cases h : readTitle ch j.contract j.original j.terms j.part <;>
      cases k : readTitle ch j.contract j.incoming j.terms j.part <;>
      simp [read,a,h,k,bind,Except.bind,pure,Except.pure]
  simp [read,a,bind,Except.bind,throw,throwThe,MonadExceptOf.throw]

end JointSale

end Path
end Succession
end IdentityCheck
end Posting
end History
end Obligations.Audit.FiniteConsistency
