import Audit.BookChronologyProgram
import Audit.BookColumns
namespace Obligations.Audit.BookSuretyPayment
open Consistency Composition PaymentAllocation PaymentConsistency PaymentDischargeConsistency
open Surety SuretyConsistency

variable (h : Assessment RepeatHistory Unit) (other : Nat)

def tender : Assessment PaymentConsistency.History Unit :=
  ⟨⟨⟨h.history.afterDebtor,other⟩,h.history.cash,.only .first⟩,h.cut,h.knownThrough,()⟩

def net := forDistribution (tender h other)
def credited := min h.history.cash h.history.afterDebtor
def shares : Amounts := ⟨credited h,0⟩

def balance : Account → Nat
  | .debt .first => h.history.afterDebtor - credited h
  | .debt .second => other
  | .unapplied => h.history.cash - credited h

theorem admissible (clock : h.knownThrough.before h.cut = false) :
    distribution.admissible (net h other) ∧ settlement.admissible (tender h other) := by
  have cap := Nat.min_le_right h.history.cash h.history.afterDebtor
  have ok : settlement.admissible (tender h other) :=
    ⟨clock,Nat.le_trans cap (Nat.le_add_right _ other),cap⟩
  exact ⟨ok,ok⟩

theorem allowed : (tender h other).history.order.Allows (tender h other).history.balances
    (credited h) (shares h) :=
  ⟨Nat.min_le_right _ _,Nat.zero_le _,rfl,rfl⟩

theorem allocation (clock : h.knownThrough.before h.cut = false) (x : Amounts) :
    Witness distribution (net h other) x ↔ x = shares h := by
  have det (y : Amounts) (w : Witness distribution (net h other) y) : y = shares h :=
    (tender h other).history.order.shares_unique _ _ _ _ w.1 (allowed h other)
  obtain ⟨y,w⟩ := distribution_realizable _ (admissible h other clock).1
  exact ⟨det x,fun e => (e.trans (det y w).symm).symm ▸ w⟩

theorem closing (clock : h.knownThrough.before h.cut = false) (x : Account → Nat) :
    Witness settlement (tender h other) x ↔ x = balance h other := by
  have det (y : Account → Nat) (w : Witness settlement (tender h other) y) : y = balance h other := by
    obtain ⟨v,hv,eq⟩ := w.1
    have same := (tender h other).history.order.shares_unique _ _ _ _ hv (allowed h other)
    subst v
    rw [eq]
    funext k
    rcases k with (_|_)|_ <;> rfl
  obtain ⟨y,w⟩ := settlement_realizable _ (admissible h other clock).2
  exact ⟨det x,fun e => (e.trans (det y w).symm).symm ▸ w⟩

theorem paid (ordered : repeatModel.admissible h) (x : PaymentSplit) :
    Witness repeatModel h x ↔ x = splitPayment h.history.cash h.history.beforeDebtor h.history.afterDebtor := by
  obtain ⟨y,w⟩ := repeat_realizable _ ordered
  exact ⟨fun v => (repeat_iff _ ordered x).mp v.1,fun e =>
    (e.trans ((repeat_iff _ ordered y).mp w.1).symm).symm ▸ w⟩

end Obligations.Audit.BookSuretyPayment
