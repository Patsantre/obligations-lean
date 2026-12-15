import Audit.BookThirdRegisterBalance
namespace Obligations.Audit.BookThirdRegister
open ThirdPartyPayment BookPayer
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

open BookFill BookFill.ChargeTests BookReadings BookChoiceGroups BookReceipt
open Consistency Composition
local notation "T" => Terms.mk none IndependentGuarantee.AssignmentClause.prohibited
abbrev Received := BookReceiveRegister.Version
abbrev Timeline := Nat → Balance × Balance
def chain (u : Received) (b : SarbashBasis) : Timeline := fun d =>
  let e := BookReceiveRegister.entry u d
  (balance b e.shown,balance b e.liberal)

def matched (u : Received) (v : Version) (x : bundle.values) (r : Timeline) :=
  (∀ d, account v u.route d (r d).1 ∧ account v (broad u.route) d (r d).2) ∧
  (r 3).1.seller = (x (.inr .payer)).sellerPrincipal ∧
  (r 3).1.payer = (x (.inr .payer)).acquiredPrincipal

def fits (v : Version) := match v.basis with
  | .independentUncompensatedInterest => true
  | _ => false

theorem basisExact (v : Version) :
    fits v = true ↔ v.basis = .independentUncompensatedInterest := by
  unfold fits
  cases v.basis <;> simp

theorem matchedExact (ns : BookChoiceGroups.Case) (x : bundle.values)
    (h : bundle.solved T sarbash (rows ns) x) (u : Received) (ok : BookReceiveRegister.fits u = true)
    (v : Version) (r : Timeline) :
    matched u v x r ↔ fits v = true ∧ r = chain u v.basis := by
  have sol : Block.solved T sarbash (tillBlock counter) (tillSource counter)
      (fun i => x (.inr i)) := fun i => h (.inr i)
  obtain ⟨_,claim,seller,_⟩ := counter_test _ sol
  have cr : (BookReceiveRegister.entry u 3).shown = 1000 := by
    simp only [BookReceiveRegister.fits,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact ok.2
  have atThree : (chain u v.basis 3).1.seller = 2000 ∧
      (chain u v.basis 3).1.payer = ThirdPartyConsistency.acquired v.basis 3000 2000 := by
    simp only [chain,cr]
    exact ⟨(numerical ..).1,(numerical ..).2.2⟩
  simp only [matched,accountExact,basisExact]
  constructor
  · rintro ⟨all,_,ac⟩
    have eq : r = chain u v.basis := by
      funext d
      exact Prod.ext (all d).1 (all d).2
    rw [eq,atThree.2] at ac
    have force := ac.trans claim
    refine ⟨?_,eq⟩
    cases e : v.basis <;> rw [e] at force <;> first | rfl | contradiction
  rintro ⟨b,rfl⟩
  refine ⟨fun d => ⟨rfl,rfl⟩,atThree.1.trans seller.symm,?_⟩
  rw [atThree.2,b]
  exact claim.symm

theorem sameChain (u w : Received) (v y : Version)
    (e : BookReceiveRegister.entry u = BookReceiveRegister.entry w)
    (a : fits v = true) (b : fits y = true) :
    chain u v.basis = chain w y.basis := by
  unfold chain
  rw [e,(basisExact _).mp a,(basisExact _).mp b]

end Obligations.Audit.BookThirdRegister
