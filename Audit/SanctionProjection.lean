import Audit.ResidualInterest

namespace Obligations.Audit.SanctionProjection
open Consistency Composition Damages CourtOffsetConsistency CourtInterestSettlement
open ResidualInterest ResidualArchive InterestPaymentEvidence
open Repeated.AwardsLedger (Snapshot view)
open AwardArchive (Request)
open DefaultInterestConsistency (applyPayments)

def combined (a l n : Nat) (paid : AmountsDue) :=
  allocate ⟨a,n,l-a-n⟩ paid

def separate (a l i d : Nat) := applyPayments (a,l-a) (i,d)

theorem separate_total (a l i d : Nat) :
    (separate a l i d).1 + (separate a l i d).2 = max a l - (i+d) := by
  simp only [separate,applyPayments]
  omega

theorem combined_total (a l n : Nat) (p : AmountsDue) :
    (combined a l n p).total = max (a+n) l - p.total := by
  unfold combined
  rw [conservation]
  simp only [AmountsDue.total]
  omega

theorem combined_interest (a l n : Nat) (p : AmountsDue) :
    (combined a l n p).interest = min (a-p.interest) (combined a l n p).total := by
  rw [combined_total]
  simp only [combined,allocate,AmountsDue.total]
  omega

theorem combined_fine (a l n : Nat) (p : AmountsDue) :
    let v := combined a l n p
    v.penalty = min (n-p.penalty) (v.penalty+v.damages) := by
  simp only [combined,allocate]
  omega

/-- Реконструкция двух проекций. В каждой вторая координата включает
оставшуюся часть взыскания сверх первого компонента. -/
def Matches (v : AmountsDue) (fine interest : Nat × Nat) :=
  fine = (v.penalty,v.interest+v.damages) ∧ interest = (v.interest,v.penalty+v.damages)

def test (a b l : Nat) (p : AmountsDue) (n : Nat) :=
  let target := max b l - (p.interest+p.damages)
  let i := b-p.interest-(p.damages-(l-b))
  max (a+n) l - p.total = target ∧
  max n l - (p.penalty+p.damages) = target ∧
  min (a-p.interest) target = i ∧
  (n-p.penalty-(p.damages-(l-n))) + i ≤ target

theorem matches_iff (a b l : Nat) (p : AmountsDue) (n : Nat) :
    Matches (combined a l n p) (separate n l p.penalty p.damages)
      (separate b l p.interest p.damages) ↔ test a b l p n := by
  let v := combined a l n p
  let fine := separate n l p.penalty p.damages
  let interest := separate b l p.interest p.damages
  change Matches v fine interest ↔ _
  have f : fine.1+fine.2 = max n l - (p.penalty+p.damages) := separate_total ..
  have i : interest.1+interest.2 = max b l - (p.interest+p.damages) := separate_total ..
  have fmin : fine.1 = min (n-p.penalty) (fine.1+fine.2) := by
    simp only [fine,separate,applyPayments]
    omega
  have t : v.total = max (a+n) l - p.total := combined_total ..
  have vi : v.interest = min (a-p.interest) v.total := combined_interest ..
  have vf : v.penalty = min (n-p.penalty) (v.penalty+v.damages) := combined_fine ..
  change _ ↔ max (a+n) l - p.total = max b l - (p.interest+p.damages) ∧
    max n l - (p.penalty+p.damages) = max b l - (p.interest+p.damages) ∧
    min (a-p.interest) (max b l - (p.interest+p.damages)) = interest.1 ∧
    fine.1 + interest.1 ≤ max b l - (p.interest+p.damages)
  rw [← t,← f,← i]
  unfold AmountsDue.total at vi ⊢
  clear t f i
  constructor
  · rintro ⟨e,g⟩
    rw [e,g]
    simp only
    clear vf fmin
    omega
  · intro facts
    have same : interest.1 = v.interest := by rw [vi,facts.1,facts.2.2.1]
    have eq : fine.1 = v.penalty := by
      obtain ⟨total,other,_,limit⟩ := facts
      clear vi
      omega
    clear vf fmin vi
    exact ⟨Prod.ext eq (by simp only; omega),Prod.ext same (by simp only; omega)⟩

private theorem level (l paid target : Nat) : NatInterval (fun x => max x l - paid = target) := by
  intro x y z xy yz left right
  omega

theorem convex (a b l : Nat) (p : AmountsDue) : NatInterval (test a b l p) := by
  intro x y z xy yz left right
  unfold test at *
  dsimp only at *
  obtain ⟨a₁,b₁,c,_⟩ := left
  obtain ⟨a₂,b₂,_,d⟩ := right
  refine ⟨?_,?_,c,?_⟩
  · exact level l p.total _ _ _ _ (Nat.add_le_add_left xy a) (Nat.add_le_add_left yz a) a₁ a₂
  · exact level l _ _ _ _ _ xy yz b₁ b₂
  · clear a₁ a₂ b₁ b₂ c
    have mono : y-p.penalty-(p.damages-(l-y)) ≤ z-p.penalty-(p.damages-(l-z)) := by
      clear d
      omega
    exact Nat.le_trans (Nat.add_le_add_right mono _) d

variable {K P I : Type} [DecidableEq K] [DecidableEq P]
variable (h : Hearing K P) (terms : TariffFile K P) (f : File K P) (r : Request)
  (s : Snapshot K P) (rows : List (Receipt K P)) (t : Terms K P) (price : DefaultInterest.Priced)

def fineCase (n : Nat) : Assessment (OffsetDamagesConsistency.History K P) Unit :=
  ⟨⟨s.ledger.file,n,s.ledger.loss,rows.filter (fun row => row.credit matches .restored _),
    rows.filter (·.credit == .paidPenalty),rows.filter (·.credit == .paidDamages)⟩,s.cut,s.known,()⟩

def interestCase : Assessment (DefaultInterestConsistency.History K P) Unit :=
  ⟨history t price s rows,s.cut,s.known,()⟩

def Agree (n : Nat) :=
  ∃ v out, balances (view h s) s.ledger.file t n = .ok v ∧
    Witness (OffsetDamagesConsistency.model K P) (fineCase s rows n)
      (v.penalty,v.interest+v.damages) ∧
    Witness (DefaultInterestConsistency.model K P) (interestCase s rows t price) out ∧
    out.interest = .ok v.interest ∧ out.damages = .ok (v.penalty+v.damages)

private theorem sums (kind : Credit K) :
    sumCredits (rows.filter (fun row => row.credit == kind)) kind = sumCredits rows kind :=
  PerformanceInKind.CourtPayment.sumCredits_filter rows kind _ (by intro row _ e; simp [e])

theorem fine_value (n : Nat) (v : Nat × Nat)
    (w : Witness (OffsetDamagesConsistency.model K P) (fineCase s rows n) v) :
    v = separate n s.ledger.loss.net (totals rows).penalty (totals rows).damages := by
  rw [w.1.1]
  change separate n s.ledger.loss.net (sumCredits (rows.filter (·.credit == .paidPenalty)) .paidPenalty)
    (sumCredits (rows.filter (·.credit == .paidDamages)) .paidDamages) = _
  rw [sums,sums]
  rfl

theorem interest_value (out : DefaultInterest.Claims K P)
    (w : Witness (DefaultInterestConsistency.model K P) (interestCase s rows t price) out) :
    let pair := separate price.accrued.amount s.ledger.loss.net (totals rows).interest (totals rows).damages
    out.interest = .ok pair.1 ∧ out.damages = .ok pair.2 := by
  rw [w.1.1]
  have e : separate price.accrued.amount s.ledger.loss.net
      (sumCredits (rows.filter (·.credit == .paidInterest395)) .paidInterest395)
      (sumCredits (rows.filter (·.credit == .paidDamages)) .paidDamages) =
      separate price.accrued.amount s.ledger.loss.net (totals rows).interest (totals rows).damages := by
    rw [sums,sums]
    rfl
  rw [← e]
  exact ⟨rfl,rfl⟩

theorem agree_iff (ok : Linked h terms f r s rows)
    (rated : Priced (view h s) s.ledger.file t price)
    (valid : (DefaultInterestConsistency.model K P).admissible (interestCase s rows t price))
    (n : Nat) :
    Agree h s rows t price n ↔ test price.awarded price.accrued.amount s.ledger.loss.net (totals rows) n := by
  have full : s.ledger.file.limit = .full := valid.2.2.2.2.2.2.2.2.2.1
  have noTerms : s.ledger.file.limitTerms = none := valid.2.2.2.2.2.2.2.2.2.2.1
  have bound : ResidualAward.measure s.ledger.file s.cut s.known
      (s.ledger.loss.net-price.awarded-n) = .ok (s.ledger.loss.net-price.awarded-n) := by
    apply ResidualAward.same
    simp only [File.boundedDamages,noTerms,full]
    rfl
  let v := combined price.awarded s.ledger.loss.net n (totals rows)
  have read : balances (view h s) s.ledger.file t n = .ok v :=
    (raw_iff _ _ _ _ _ _ _ _ _ ok rated _).mpr ⟨_,bound,rfl⟩
  rw [← matches_iff]
  constructor
  · rintro ⟨u,out,calcOk,fw,iw,left,right⟩
    have eq := Except.ok.inj (calcOk.symm.trans read)
    subst u
    obtain ⟨l,d⟩ := interest_value _ _ _ _ _ iw
    exact ⟨(fine_value _ _ _ _ fw).symm,Prod.ext (Except.ok.inj (l.symm.trans left))
      (Except.ok.inj (d.symm.trans right))⟩
  · rintro ⟨fine,interest⟩
    have admissible : (OffsetDamagesConsistency.model K P).admissible (fineCase s rows n) :=
      ⟨full,noTerms,ReceiptHistory.select_checked _ _ _ _ ok.read,
        ReceiptHistory.select_checked _ _ _ _ ok.read,ReceiptHistory.select_checked _ _ _ _ ok.read,ok.value⟩
    obtain ⟨u,fw⟩ := OffsetDamagesConsistency.offset_realizable (fineCase s rows n) admissible
    obtain ⟨out,iw⟩ := DefaultInterestConsistency.interest_realizable (interestCase s rows t price) valid
    obtain ⟨l,d⟩ := interest_value _ _ _ _ _ iw
    rw [interest] at l d
    have eq := (fine_value _ _ _ _ fw).trans fine
    rw [eq] at fw
    exact ⟨v,out,read,fw,iw,l,d⟩

end Obligations.Audit.SanctionProjection
