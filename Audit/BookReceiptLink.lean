import Audit.BookReceiptAgreement
import Audit.BookTermsTests
namespace Obligations.Audit.BookReceipt
open Consistency Composition

open ProperRecipient RecipientPayment RecipientConsistency PaymentAllocation
variable {K P I : Type} {s : Sales K P I} {t : Tender s}

def original (a : Assessment (History t) Unit) : Context t :=
  ⟨a.history.file.opening,a.history.requested,a.history.readyOnlyForProof⟩

variable [DecidableEq K] [DecidableEq P]
variable (a : Assessment (History t) Unit)
local notation "R" => fromHandover t a.history.file.handover

theorem preserves (o : Outcome) (w : Witness recipient a o) :
    Witness recipient (view (original a) R a.cut.day) o := by
  rw [read_day,forced a o w]
  unfold result
  rw [single]
  rfl

theorem overlap (o : Outcome) (w : Witness recipient a o) :
    Witness recipient (view (original a) (broad R) a.cut.day) o ↔
      report R a.cut.day t = some o.credited := by
  rw [← same_day (original a)]
  refine ⟨fun h => ⟨o,preserves a o w,h,rfl⟩,?_⟩
  rintro ⟨x,h,g,_⟩
  have eq := ((read_day ..).mp h).trans ((read_day ..).mp (preserves a o w)).symm
  subst x
  exact g

open BookFill BookFill.ChargeTests BookReadings
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000
variable {B : Type} [DecidableEq B] (u : Till P B)

def fileAt : Assessment (History (BookCash.target u.cash u.before)) Unit :=
  let m := BookCash.assessment u.file u.cash u.before
  ⟨ThirdPartyReceipt.recipient m.history.toFile,m.cut,m.cut,()⟩

def cashRoute := fromHandover u.cash.tender u.cash.handover

theorem till_result (terms : BookReadings.Terms) (r : Profile)
    (y : Block.values (tillBlock u)) (h : Block.solved terms r (tillBlock u) (tillSource u) y) :
    Witness recipient (view (original (fileAt u)) (broad (cashRoute u)) (fileAt u).cut.day)
      (y .recipient) ↔
    report (cashRoute u) (fileAt u).cut.day u.cash.tender = some (y .recipient).credited :=
  overlap (fileAt u) _ (h .recipient)

variable (z : Block.values (tillBlock counter))

def cashReport :=
  (∃ os : Nat → Outcome, os 3 = z .recipient ∧ ∀ k,
    Witness recipient (view (original (fileAt counter)) (cashRoute counter) k) (os k) ∧
    Witness recipient (view (original (fileAt counter)) (broad (cashRoute counter)) k) (os k)) ∧
  (z .recipient).credited = (z .payer).acquiredPrincipal ∧
  (z .recipient).credited + 500 = counter.cash.handover.cash.amount ∧
  (z .recipient).designated.principal = (z .payer).sellerPrincipal

theorem cash_exact (h : Block.solved ⟨none,.prohibited⟩ sarbash (tillBlock counter)
    (tillSource counter) z) : cashReport z := by
  have direct := preserves (fileAt counter) (z .recipient) (h .recipient)
  obtain ⟨os,both⟩ := (all_days (original (fileAt counter)) (cashRoute counter)).mpr (by decide)
  have link : os 3 = z .recipient :=
    ((read_day ..).mp (both 3).1).trans ((read_day ..).mp direct).symm
  obtain ⟨cr,ac,seller,_⟩ := counter_test z h
  refine ⟨⟨os,link,both⟩,cr.trans ac.symm,by rw [cr]; rfl,?_⟩
  rw [seller,forced (fileAt counter) _ (h .recipient)]
  rfl

end Obligations.Audit.BookReceipt
