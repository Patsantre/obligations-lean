import Audit.BookSetoffNoticeCase
import Audit.BookSetoffNoticeJournal
import Audit.SetoffAmountConsistency
namespace Obligations.Audit.BookSetoffNotice
open AssignedSetoff
open Surety (Moment)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

open Consistency Composition SetoffAmountConsistency
variable {P : Type} [DecidableEq P]

def answer (r : AssignedSetoff.Result P) (cut : Moment) (v : Nat × Nat) :=
  Witness (SetoffAmountConsistency.model P) ⟨r,cut,cut,()⟩ v

theorem exact_answer (r : AssignedSetoff.Result P) (cut : Moment) (v : Nat × Nat) :
    answer r cut v ↔ v = (r.applied,r.holderRemaining) := by
  obtain ⟨w,hw⟩ := assignment_realizable ⟨r,cut,cut,()⟩ trivial
  have uniq (z : Nat × Nat) (h : answer r cut z) : z = (r.applied,r.holderRemaining) :=
    Prod.ext h.1.1 (h.2 () () (.leftWithHolder _) rfl).symm
  exact ⟨uniq v,fun e => (e.trans (uniq w hw).symm).symm ▸ hw⟩

theorem joint (c : Case P) (other : Discharge.Book String P)
    (basis : Basis P) (n : Setoff.Notice P) (awareness) (earlyScope)
    (results : Reading → AssignedSetoff.Result P)
    (runs : ∀ r, assess c other basis n r awareness earlyScope = .ok (some (results r))) :
    ∃ cut state, n.delivered = some cut ∧ c.chain.atTime cut = .ok state ∧
      (∀ r, (results r).holder = state.account.holder ∧
        (results r).retained = state.account.retained ∧
        state.account.discharged + state.account.retained +
          (results r).holderRemaining + (results r).applied = c.chain.base.claim.quantity) ∧
      (∃ v : Reading → Nat × Nat, (∀ r, answer (results r) cut (v r)) ∧
        (∀ u : Reading → Nat × Nat, (∀ r, answer (results r) cut (u r)) → u = v) ∧
        (∀ i j, v i = v j ↔ (results i).applied = (results j).applied)) := by
  obtain ⟨cut,state,hit,snap,_⟩ := assessed_account _ _ _ _ _ _ _ _ (runs .sarbash2016)
  have law (r : Reading) := assessed_balance _ _ _ _ _ _ _ _ (runs r)
  have facts (r : Reading) : (results r).holder = state.account.holder ∧
      (results r).retained = state.account.retained ∧
      state.account.discharged + state.account.retained +
        (results r).holderRemaining + (results r).applied = c.chain.base.claim.quantity := by
    obtain ⟨t,s,arrived,ok,holder,kept,valid,total⟩ := law r
    rw [hit] at arrived
    cases arrived
    rw [snap] at ok
    cases ok
    rw [kept,show (results r).ledger.applied n.id = (results r).applied from valid.1.1] at total
    exact ⟨holder,kept,total⟩
  refine ⟨cut,state,hit,snap,facts,fun r => ((results r).applied,(results r).holderRemaining),
    fun r => (exact_answer ..).mpr rfl,fun u hu => funext fun i => (exact_answer ..).mp (hu i),?_⟩
  intro i j
  constructor
  · exact fun e => congrArg Prod.fst e
  · intro e
    have a := (facts i).2.2
    have b := (facts j).2.2
    exact Prod.ext e (by dsimp; omega)
end Obligations.Audit.BookSetoffNotice
