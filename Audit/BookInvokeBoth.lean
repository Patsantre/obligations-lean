import Audit.BookIncomingTests
import Obligations.DebtAssumptionDefences
namespace Obligations.Audit.BookInvoke
open DebtAssumption
open Surety (Moment)
variable {K P I : Type} [DecidableEq K] [DecidableEq P] [DecidableEq I]

variable (f : File K P I) (cut known : Moment) (s : Running K P f.debt.claim.quantity)
  (d : Decision)

theorem common (atCut : f.atTime cut known = .ok (s,d)) (joins : d.mode.owesIncoming = true) (arose : Moment) (ready : cut.before arose = false) :
    let a := f.agreement.ref
    f.canInvoke a.incoming ⟨a.contract,a.debt,a.creditor,arose,.common⟩ cut known = .ok true := by
  simp [File.canInvoke,atCut,joins,ready,bind,Except.bind]
  rfl

theorem another (atCut : f.atTime cut known = .ok (s,d)) (joins : d.mode.owesIncoming = true) (c : ClaimTransfer.Claim K P I) (n : Nat) (ok : Bool)
    (other : c.creditor ≠ f.agreement.ref.incoming) :
    f.setoff f.agreement.ref.incoming c n ok cut known =
      .ok ⟨.belongsToAnother,s.account.remaining,c.quantity⟩ := by
  simp [File.setoff,atCut,joins,other,bind,Except.bind]
  rfl

theorem own (atCut : f.atTime cut known = .ok (s,d)) (joins : d.mode.owesIncoming = true) (c : ClaimTransfer.Claim K P I) (n : Nat)
    (mine : c.creditor = f.agreement.ref.incoming) (back : c.debtor = f.agreement.ref.creditor)
    (different : c.id ≠ f.agreement.ref.debt) (same : c.item = f.debt.claim.item)
    (cash : c.monetary = true) (money : f.debt.claim.monetary = true) :
    let used := min s.account.remaining (min c.quantity n)
    f.setoff f.agreement.ref.incoming c n true cut known =
      .ok ⟨.ownClaim,s.account.remaining-used,c.quantity-used⟩ := by
  have bal := oneExternalBalance s 1 (min c.quantity n)
  simp [File.setoff,atCut,joins,mine,back,different,same,cash,money,bind,Except.bind,
    pure,Except.pure,PluralObligation.Recourse.effectiveSetoff]
  simp [PluralObligation.Account.creditable,PluralObligation.Account.claimAmount] at bal ⊢
  constructor <;> omega

end Obligations.Audit.BookInvoke
