import Audit.BookPayersSearch
namespace Obligations.Audit.BookPayers
open IndependentGuarantee.Variation ReturnCapacity

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
variable {K : Type} [DecidableEq K]
open ReturnRegister
variable (ls : List (RecoveryLine String)) (cs : List (Row String))

open BookTransferLog (Back Refund Report merge check state through stamp)
open BookBankGap (actual)
open BookCoercion (Reading)
open BookAuthorArchive (Queries)
open IndependentGuarantee.BeneficiaryLiability (Causation)
variable (zs : List (Slice String)) (mode : Reading) (date : Bool) (d : Int)
  (court : Nat) (qs : Queries) (xs : List Back) (ys : List Refund) (rs : Report)
  (x : Nat) (c : Causation) (u v : Nat)
open IndependentGuarantee.BeneficiaryLiability
open BookTransferLog (points timeline account)
open BookUnified (ledger105 burden)

def curve := BookRecoup.curve (points (merge xs ys) rs) d (timeline (merge xs ys))

def dossier :=
  {BookExpenseLink.evidence none x c with
    allocation := fun s loss => some (BookBeneficiary.assigned loss (curve d xs ys rs s.principal))
    restored := ys}

def bankFile := BookBank.file ledger105 true

def matchesAward (a : Award String String) :=
  a.paymentLoss = ⟨d.toNat,burden d,0⟩ ∧
  a.bankCapitalCeiling = some (BookBank.borne ledger105 - (state (merge xs ys) actual.cut).bank) ∧
  a.bankBalance = u ∧ a.principalBalance = v

instance (a : Award String String) : Decidable (matchesAward d xs ys u v a) := by
  unfold matchesAward;infer_instance

local instance : DecidableEq (RecoveryLine String) := fun a b => by
  obtain ⟨t,i,p,r⟩ := a
  obtain ⟨u,j,q,s⟩ := b
  by_cases e : t = u ∧ i = j ∧ p = q ∧ r = s
  · exact isTrue (RecoveryLine.mk.injEq .. ▸ e)
  exact isFalse (fun h => e (RecoveryLine.mk.inj h))

def original :=
  (∃ book, bankFile.performanceRecovery (account xs) actual.cut = .ok book ∧
    ls.filter (fun (l : RecoveryLine String) => l.demand == "т") = book.outlays) ∧
  ∃ a, assess bankFile (account xs) (dossier d xs ys rs x c) actual.cut = .ok a ∧
    matchesAward d xs ys u v a

def compare :=
  match bankFile.performanceRecovery (account xs) actual.cut,
      assess bankFile (account xs) (dossier d xs ys rs x c) actual.cut with
  | .ok book,.ok a => decide (ls.filter (fun (l : RecoveryLine String) => l.demand == "т") = book.outlays ∧
      matchesAward d xs ys u v a)
  | _,_ => false

theorem comparison :
    compare ls d xs ys rs x c u v = true ↔ original ls d xs ys rs x c u v := by
  unfold compare original
  cases bankFile.performanceRecovery (account xs) actual.cut <;>
    cases assess bankFile (account xs) (dossier d xs ys rs x c) actual.cut <;> simp

end Obligations.Audit.BookPayers
