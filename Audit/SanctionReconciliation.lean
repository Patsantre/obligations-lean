import Audit.SanctionHistory

namespace Obligations.Audit.SanctionProjection
open Consistency Composition Damages CourtOffsetConsistency CourtInterestSettlement
open ResidualInterest ResidualArchive InterestPaymentEvidence
open Repeated.AwardsLedger (Snapshot view)
open AwardArchive (Request)

/-- Прежняя переплата остаётся в расчёте при изменении состава взыскания. -/
def revise (pair : Nat × Nat) (oldAmount paid newAmount additionalPaid : Nat) :=
  pair.1 + pair.2 + (newAmount-oldAmount) -
    ((oldAmount-newAmount) + (paid-oldAmount) + additionalPaid)

theorem revise_exact (pair : Nat × Nat) (old paid next extra : Nat)
    (total : pair.1 + pair.2 = old-paid) :
    revise pair old paid next extra = next-(paid+extra) := by
  unfold revise
  rw [total]
  omega

def distribute (a n : Nat) (p : AmountsDue) (total : Nat) : AmountsDue :=
  let interest := min (a-p.interest) total
  let fine := min (n-p.penalty) (total-interest)
  ⟨interest,fine,total-interest-fine⟩

theorem distribute_exact (a l n : Nat) (p : AmountsDue) :
    distribute a n p (max (a+n) l - p.total) = combined a l n p := by
  rw [← combined_total]
  have i := combined_interest a l n p
  have f := combined_fine a l n p
  let v := combined a l n p
  change v.penalty = min (n-p.penalty) (v.penalty+v.damages) at f
  change distribute a n p v.total = v
  unfold distribute
  rw [← i]
  have rest : v.total-v.interest = v.penalty+v.damages := by unfold AmountsDue.total; omega
  change AmountsDue.mk v.interest (min (n-p.penalty) (v.total-v.interest))
    (v.total-v.interest-min (n-p.penalty) (v.total-v.interest)) = v
  rw [rest,← f,Nat.add_sub_cancel_left]

def fromFine (a l n : Nat) (p : AmountsDue) (pair : Nat × Nat) :=
  distribute a n p (revise pair (max n l) (p.penalty+p.damages) (max (a+n) l) p.interest)

def fromInterest (a b l n : Nat) (p : AmountsDue) (pair : Nat × Nat) :=
  distribute a n p (revise pair (max b l) (p.interest+p.damages) (max (a+n) l) p.penalty)

theorem converge (a b l n : Nat) (p : AmountsDue) :
    fromFine a l n p (separate n l p.penalty p.damages) = combined a l n p ∧
    fromInterest a b l n p (separate b l p.interest p.damages) = combined a l n p := by
  unfold fromFine fromInterest
  rw [revise_exact _ _ _ _ _ (separate_total ..),revise_exact _ _ _ _ _ (separate_total ..)]
  have left : p.penalty+p.damages+p.interest = p.total := by unfold AmountsDue.total; omega
  have right : p.interest+p.damages+p.penalty = p.total := by unfold AmountsDue.total; omega
  rw [left,right]
  exact ⟨distribute_exact ..,distribute_exact ..⟩

variable {K P I : Type} [DecidableEq K] [DecidableEq P]
variable (h : Hearing K P) (terms : TariffFile K P) (f : File K P) (r : Request)
  (s : Snapshot K P) (rows : List (Receipt K P)) (t : Terms K P) (price : DefaultInterest.Priced)

def Reconciled (n : Nat) :=
  let p := totals rows
  let l := s.ledger.loss.net
  ∃ fine out i d v,
    Witness (OffsetDamagesConsistency.model K P) (fineCase s rows n) fine ∧
    Witness (DefaultInterestConsistency.model K P) (interestCase s rows t price) out ∧
    out.interest = .ok i ∧ out.damages = .ok d ∧
    fromFine price.awarded l n p fine = v ∧
    fromInterest price.awarded price.accrued.amount l n p (i,d) = v ∧
    balances (view h s) s.ledger.file t n = .ok v

theorem reconcile (ok : Linked h terms f r s rows)
    (rated : Priced (view h s) s.ledger.file t price)
    (valid : (DefaultInterestConsistency.model K P).admissible (interestCase s rows t price))
    (n : Nat) : Reconciled h s rows t price n := by
  have full : s.ledger.file.limit = .full := valid.2.2.2.2.2.2.2.2.2.1
  have noTerms : s.ledger.file.limitTerms = none := valid.2.2.2.2.2.2.2.2.2.2.1
  have admissible : (OffsetDamagesConsistency.model K P).admissible (fineCase s rows n) :=
    ⟨full,noTerms,ReceiptHistory.select_checked _ _ _ _ ok.read,
      ReceiptHistory.select_checked _ _ _ _ ok.read,ReceiptHistory.select_checked _ _ _ _ ok.read,ok.value⟩
  obtain ⟨fine,fw⟩ := OffsetDamagesConsistency.offset_realizable (fineCase s rows n) admissible
  obtain ⟨out,iw⟩ := DefaultInterestConsistency.interest_realizable (interestCase s rows t price) valid
  obtain ⟨i,d⟩ := interest_value _ _ _ _ _ iw
  have bound : ResidualAward.measure s.ledger.file s.cut s.known
      (s.ledger.loss.net-price.awarded-n) = .ok (s.ledger.loss.net-price.awarded-n) := by
    apply ResidualAward.same
    simp only [File.boundedDamages,noTerms,full]
    rfl
  have eq := converge price.awarded price.accrued.amount s.ledger.loss.net n (totals rows)
  refine ⟨fine,out,_,_,_,fw,iw,i,d,?_,eq.2,
    (raw_iff _ _ _ _ _ _ _ _ _ ok rated _).mpr ⟨_,bound,rfl⟩⟩
  rw [fine_value _ _ _ _ fw]
  exact eq.1

theorem all_dates (requests : I → Request) (snap : I → Snapshot K P)
    (journal : I → List (Receipt K P)) (prices : I → DefaultInterest.Priced)
    (accepted : ∀ j, load h terms f (requests j) = .ok (snap j,journal j)) (j₀ : I)
    (free : ∀ j, (requests j).observed = AwardArchive.unrestricted)
    (rated : ∀ j, Priced (view h (snap j)) (snap j).ledger.file t (prices j))
    (valid : ∀ j, (DefaultInterestConsistency.model K P).admissible
      (interestCase (snap j) (journal j) t (prices j))) :
    ∃ x, ∀ j, Outcome h f t (prices j) terms (requests j) (snap j) (journal j) x ∧
      ∀ n, x = some n → Reconciled h (snap j) (journal j) t (prices j) n := by
  obtain ⟨x,all⟩ := ResidualClause.common _ _ _ _ _ _ accepted j₀
  refine ⟨x,fun j => ?_⟩
  have ok := loaded _ _ _ _ _ _ (accepted j)
  have both := reconcile _ _ _ _ _ _ _ _ ok (rated j) (valid j)
  refine ⟨(exact_at _ _ _ _ _ _ _ _ ok (rated j) (free j) x).mpr ⟨all j,?_⟩,fun n _ => both n⟩
  intro n _
  obtain ⟨_,_,_,_,v,_,_,_,_,_,_,read⟩ := both n
  obtain ⟨z,b,_⟩ := (raw_iff _ _ _ _ _ _ _ _ _ ok (rated j) v).mp read
  exact ⟨z,b⟩

end Obligations.Audit.SanctionProjection
