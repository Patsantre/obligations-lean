import Audit.BookOrderCompactPostingIdentitySuccessionPathOrder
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

inductive Material (P : Type) where
  | sequence (file : Path.File P)
  | creditor (c : ClaimTransfer.Principal P)
  | debtor (a : DebtAssumption.Agreement String P) (facts : DebtAssumption.Facts String P) (face : Nat)

inductive Issue where
  | missing (d : DebtId)
  | transfer (e : ClaimTransfer.Issue)
  | assumption (e : DebtAssumption.Problem)
  | ledger (e : Damages.Issue String)
  | path (e : Path.Failure)
  | future | inconsistentShares

structure Frame (P : Type) where
  source : Card P
  parties : Nat → Option (Roles P)

def debtors (a : DebtAssumption.Agreement String P) : DebtAssumption.Mode → Debtors P
  | .originalOnly => .sole a.ref.original
  | .replacement => .sole a.ref.incoming
  | .solidary => .solidary a.ref.original a.ref.incoming
  | .subsidiary => .subsidiary a.ref.original a.ref.incoming

def byAgreement (a : DebtAssumption.Agreement String P) (n : Nat) (d : DebtAssumption.Decision) :
    Frame P :=
  ⟨⟨⟨a.ref.contract,a.ref.debt,a.ref.original,a.ref.creditor⟩,n⟩,
    fun _ => some ⟨debtors a d.mode,a.ref.creditor⟩⟩

variable (c : ClaimTransfer.Principal P)
abbrev Chain := ClaimTransfer.ChainState String P c.chain.base.claim.quantity

def shares (g : Option ClaimTransfer.GrantedPart) (a : Chain c) : Shares P :=
  ⟨⟨c.price.target,c.chain.base.claim.quantity⟩,a.account.holder,c.denominated.scope g,
    a.account.holderBalance,a.account.retained,a.account.byIdentity⟩

theorem conserved (g : Option ClaimTransfer.GrantedPart) (a : Chain c) :
    let s := shares c g a
    s.held + s.retained + a.account.byPerformance + s.extinguished = s.source.face := by
  have v := a.account.methodsAccounted
  have u := a.account.withinRemaining
  simp only [shares,ClaimTransfer.Account.holderBalance]
  omega

def byAssignment (s : Shares P) : Frame P := ⟨s.source,rights s⟩
instance (s : Shares P) : Decidable (fits s) := by unfold fits; infer_instance

def byPath (f : Path.File P) (a : Path.Layout P) : Frame P :=
  ⟨f.source,fun i => some (a i).current⟩

def compute (cut seen : Moment) (m : Material P) : Except Issue (Frame P) := do
  if seen.before cut then throw .future
  match m with
  | .sequence f => ((Path.run cut seen f).mapError Issue.path).map (byPath f)
  | .debtor a facts face =>
    let d ← (a.decide facts cut seen).mapError Issue.assumption
    return byAgreement a face d
  | .creditor p =>
    let state ← (p.chain.atTime cut).mapError Issue.transfer
    let row ← (p.snapshot cut).mapError Issue.transfer
    let s := shares p row.1 state
    if fits s then return byAssignment s else throw .inconsistentShares

end Succession
end IdentityCheck
end Posting
end History
end Obligations.Audit.FiniteConsistency
