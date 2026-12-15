import Audit.BookRevaluationBank

namespace Obligations.Audit.BookRevaluation
open Consistency Composition PaymentAllocation PaymentComponents DesignatedPayment WireConsistency
open BookWires BookPayments BookReadings WireBook
open Surety (Moment)
variable {K P I B L : Type} {s : Sales K P I} [DecidableEq K] [DecidableEq B]
  (w : Book s B L)
open CurrencyPayment
variable (r : Profile)
variable (f : Side → Clause)
variable [DecidableEq P] (c : BookPayments.Contract) (episode : K)

def horizon (x : Row) : Horizon := ⟨⟨x.day,0⟩,⟨x.day,0⟩⟩

def recorded (a : Position) (x : Row) (z : Position) :=
  let b := principal a.debts
  let xs := [transfer w a.debts x]
  let h := horizon x
  ∃ rs, compile c h h.cut b xs = .ok rs ∧
    certificate c h h.cut b xs rs (key w) episode r ∧
    (finish (BookPayments.initial b) rs).remaining = principal z.debts

theorem receipt (a : Position) (x : Row) (z : Position)
    (ok : settled w r f a x z) : recorded w r c episode a x z := by
  let h := horizon x
  let b := principal a.debts
  let t := transfer w a.debts x
  have clock : h.cut.before h.cut = false := by simp [Moment.before]
  have adm : BookPayments.valid (input c h b t) := by
    have validOnly (k : Side) (n : Nat) :
        PaymentDischargeConsistency.settlement.admissible
          ⟨⟨b,n,.only k⟩,h.cut,h.cut,()⟩ := by
      cases k
      · exact ⟨clock,show min n b.first ≤ b.first + b.second by omega,Nat.min_le_right ..⟩
      · exact ⟨clock,show min n b.second ≤ b.first + b.second by omega,Nat.min_le_right ..⟩
    exact validOnly x.side t.amount
  obtain ⟨p,e⟩ := exists_payment _ adm
  let recd : Record := ⟨_,p,e⟩
  have compiled : compile c h h.cut b [t] = .ok [recd] := by
    have known : h.known.before h.cut = false := clock
    simp only [compile,known,clock,Bool.or_self,Bool.false_eq_true,if_false]
    rw [run]
    have prior : t.stamp.before h.cut = false := clock
    have vis : h.cut.before t.stamp = false := clock
    simp only [vis,prior,Bool.false_eq_true,if_false]
    split
    · rename_i err
      rw [e] at err
      contradiction
    · rename_i p' e'
      have eq := Except.ok.inj (e.symm.trans e')
      subst p'
      rfl
  refine ⟨[recd],compiled,certified _ _ _ _ _ _ compiled _ episode (different w) r,?_⟩
  rw [ok.2.1]
  exact BookWires.next w c h a.debts x p e

end Obligations.Audit.BookRevaluation
