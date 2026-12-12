import Audit.ResidualClause
import Audit.InterestPaymentEvidence

namespace Obligations.Audit.ResidualInterest
open Consistency Composition Damages CourtOffsetConsistency CourtCappedAward CourtInterestSettlement
open ResidualAward ResidualArchive InterestPaymentEvidence
open Repeated.AwardsLedger (Snapshot view)
open AwardArchive (Request)
open Damages.PenaltyRecovery (grossDamages settleAmounts)

variable {K P I : Type} [DecidableEq K] [DecidableEq P]
variable (h : Hearing K P) (f : File K P) (l : Ledger h f) (n i : Nat)

theorem covered (z : Nat)
    (bound : measure f h.assessment.cut h.assessment.knownThrough (l.loss.net-i-n) = .ok z)
    (amount : Option Nat) :
    grossDamages f (.ok true) .offset (.ok n) h.assessment.cut h.assessment.knownThrough
      (.ok i) amount = .ok (amount.elim z (min z)) := by
  rw [gross_with f h l n i]
  cases amount with
  | none => exact bound
  | some p =>
    simp only [Option.elim]
    have same := shrink _ _ _ bound _ (Nat.le_refl _)
    rw [bound] at same
    have cap := Except.ok.inj same
    rw [shrink _ _ _ bound _ (Nat.min_le_left _ _)]
    congr 1
    omega

theorem unsettled (e : Issue K)
    (missing : measure f h.assessment.cut h.assessment.knownThrough (l.loss.net-i-n) = .error e) :
    (settleAmounts f (.ok true) .offset (.ok n) (.ok i) h.assessment.cut
      h.assessment.knownThrough true).damages = .error e := by
  have failed := gross_with f h l n i none
  simp only [Option.elim,missing] at failed
  simp only [settleAmounts,PenaltyRecovery.balance,failed,Id.run,Bool.not_true,
    Bool.false_eq_true,if_false,bind,Except.bind]
  rfl

structure Terms (K P : Type) where
  account : DefaultInterest.Account K P
  pricing : DefaultInterest.Pricing K P
  agreement : DefaultInterest.Arrangement K P

variable (t : Terms K P) (price : DefaultInterest.Priced)

def Priced :=
  t.agreement.ref = f.ref ∧ t.agreement.mode = .together ∧
  t.agreement.applies.atTime h.assessment.knownThrough = some true ∧
  t.account.price f t.pricing h.assessment.cut h.assessment.knownThrough = .ok price

def balances (n : Nat) := jointBalances h f n t.account t.pricing t.agreement

def posting (l : Ledger h f) (receipts : List (Receipt K P)) : AmountsDue :=
  ⟨sumCredits receipts .paidInterest395,sumCredits l.penalties .paidPenalty,
    sumCredits l.damages .paidDamages⟩

theorem calculated (ok : Priced h f t price) (receipts : List (Receipt K P))
    (read : f.entries h.assessment.cut h.assessment.knownThrough (· == .paidInterest395) = .ok receipts)
    (z : Nat) (bound : measure f h.assessment.cut h.assessment.knownThrough
      (l.loss.net-price.awarded-n) = .ok z) :
    balances h f t n = .ok (allocate ⟨price.awarded,n,z⟩ (posting h f l receipts)) := by
  obtain ⟨scope,mode,active,priced⟩ := ok
  obtain ⟨interest,fine,damages⟩ := settlement_of_gross h f l receipts n price.awarded z
    (covered _ _ l _ _ _ bound) read
  simp [balances,jointBalances,scope,mode,active,priced,interest,fine,damages,posting,
    bind,Except.bind,pure,Except.pure,Except.mapError]

theorem needed (ok : Priced h f t price) (v : AmountsDue) (read : balances h f t n = .ok v) :
    ∃ z, measure f h.assessment.cut h.assessment.knownThrough (l.loss.net-price.awarded-n) = .ok z := by
  cases e : measure f h.assessment.cut h.assessment.knownThrough (l.loss.net-price.awarded-n) with
  | ok z => exact ⟨z,rfl⟩
  | error err =>
    have missing := unsettled h f l n price.awarded err e
    obtain ⟨scope,mode,active,priced⟩ := ok
    simp [balances,jointBalances,scope,mode,active,priced,missing,bind,Except.bind,Except.mapError] at read
    repeat' first | contradiction | split at read

variable (terms : TariffFile K P) (r : Request) (s : Snapshot K P) (rows : List (Receipt K P))

theorem raw_iff (ok : Linked h terms f r s rows)
    (rated : Priced (view h s) s.ledger.file t price) (v : AmountsDue) :
    balances (view h s) s.ledger.file t n = .ok v ↔
      ∃ z, measure s.ledger.file s.cut s.known (s.ledger.loss.net-price.awarded-n) = .ok z ∧
        v = allocate ⟨price.awarded,n,z⟩ (totals rows) := by
  let ll := ledger _ _ _ _ _ _ ok
  have one (kind : Credit K) :
      sumCredits (rows.filter (fun row => row.credit == kind)) kind = sumCredits rows kind :=
    PerformanceInKind.CourtPayment.sumCredits_filter rows kind _ (by intro row _ e; simp [e])
  have eq : posting _ _ ll (rows.filter (·.credit == .paidInterest395)) = totals rows :=
    (AmountsDue.mk.injEq ..).mpr ⟨one .paidInterest395,one .paidPenalty,one .paidDamages⟩
  have predict (z : Nat) (bound : measure s.ledger.file s.cut s.known
      (s.ledger.loss.net-price.awarded-n) = .ok z) := by
    have result := calculated _ _ ll n _ _ rated _
      (ReceiptHistory.select_checked _ _ _ (· == .paidInterest395) ok.read) z bound
    rw [eq] at result
    exact result
  constructor
  · intro read
    obtain ⟨z,b⟩ := needed _ _ ll n _ _ rated v read
    exact ⟨z,b,Except.ok.inj (read.symm.trans (predict z b))⟩
  · rintro ⟨z,b,rfl⟩
    exact predict z b

open InterestPaymentHistory CourtAwardEvidence CourtCappedHistory CourtAwardParagraphs CourtAwardRange

def Outcome (x : Option Nat) :=
  let g := view h s
  Witness PenaltyConsistency.model (g.tariffAssessment terms) (some g.assessment.history.accrued) ∧
  Witness PenaltyConsistency.court g.assessment x ∧
  (∀ doc, f.penalty = some doc → r.known.before doc.known = false → x = some doc.decision.awarded) ∧
  match x with
  | none => PenaltyConsistency.court.gap g.assessment () ∧ r.observed.gapAllowed
  | some a => ∃ z v,
    measure s.ledger.file s.cut s.known (s.ledger.loss.net-price.awarded-a) = .ok z ∧
    balances g s.ledger.file t a = .ok v ∧
    r.observed.holds (.settled a v.penalty v.damages) ∧
    v.total = (AmountsDue.mk price.awarded a z).total - (totals rows).total ∧
    totals rows ∈ run (knownEvents rows ++ [.observation ⟨price.awarded,a,z⟩ v]) [⟨0,0,0⟩]

theorem exact_at (ok : Linked h terms f r s rows)
    (rated : Priced (view h s) s.ledger.file t price) (free : r.observed = AwardArchive.unrestricted) (x : Option Nat) :
    Outcome h f t price terms r s rows x ↔ s.range.admits x ∧
      ∀ a, x = some a → ∃ z, measure s.ledger.file s.cut s.known
        (s.ledger.loss.net-price.awarded-a) = .ok z := by
  obtain ⟨inc,valid⟩ := (facts_exact ..).mp ok.facts
  have tariff : (view h s).checkTariff terms s.ledger.file = .ok () := by
    have result := ok.rangeOk
    cases checked : (view h s).checkTariff terms s.ledger.file with
    | ok u => cases u; rfl
    | error err => simp [available,checked,bind,Except.bind] at result
  have eq := AwardArchive.range_of_file h terms f r s ok.history valid ok.rangeOk x
  have court : (AwardArchive.base h).admits x ↔ Witness PenaltyConsistency.court (view h s).assessment x :=
    awards_exact _ valid x
  rw [court] at eq
  constructor
  · rintro ⟨_,w,doc,extra⟩
    refine ⟨eq.mpr ⟨w,doc⟩,?_⟩
    rintro a rfl
    obtain ⟨z,_,bound,_⟩ := extra
    exact ⟨z,bound⟩
  · rintro ⟨withinRange,defined⟩
    obtain ⟨w,doc⟩ := eq.mp withinRange
    refine ⟨tariff_witness _ _ _ inc tariff,w,doc,?_⟩
    cases x with
    | none => exact ⟨⟨w.1.1,w.1.2.1,w.1.2.2.1⟩,by rw [free]; trivial⟩
    | some a =>
      obtain ⟨z,b⟩ := defined a rfl
      refine ⟨z,allocate ⟨price.awarded,a,z⟩ (totals rows),b,
        (raw_iff _ _ a _ _ _ _ _ _ ok rated _).mpr ⟨z,b,rfl⟩,by rw [free]; exact ⟨trivial,trivial,trivial⟩,conservation ..,?_⟩
      rw [known_replay]
      have zero : add ⟨0,0,0⟩ (totals rows) = totals rows := by simp [add,totals]
      rw [zero]
      simp [run]

variable (requests : I → Request) (snap : I → Snapshot K P) (journal : I → List (Receipt K P))
  (prices : I → DefaultInterest.Priced)

theorem clause_joint
    (accepted : ∀ j, load h terms f (requests j) = .ok (snap j,journal j)) (j₀ : I)
    (free : ∀ j, (requests j).observed = AwardArchive.unrestricted)
    (rated : ∀ j, Priced (view h (snap j)) (snap j).ledger.file t (prices j))
    (found : ∀ j, ∃ v, ResidualClause.extract (snap j).ledger.file (snap j).cut (snap j).known = some v) :
    ∃ x, ∀ j, Outcome h f t (prices j) terms (requests j) (snap j) (journal j) x ∧
      ∀ a, x = some a →
        let s := snap j
        let loss := s.ledger.loss.net-(prices j).awarded-a
        ∃ v status action, ResidualClause.extract s.ledger.file s.cut s.known = some v ∧
          Witness (LiabilityCapConsistency.model K P) ⟨v,s.cut,s.known,()⟩ (status,action) ∧
          measure s.ledger.file s.cut s.known loss = .ok (action loss) := by
  obtain ⟨x,all⟩ := ResidualClause.common _ _ _ _ _ _ accepted j₀
  refine ⟨x,fun j => ?_⟩
  have ok := loaded _ _ _ _ _ _ (accepted j)
  obtain ⟨v,proof⟩ := found j
  have bound := fun a => ResidualClause.assessed _ _ _ _ _ _ ok proof ((prices j).awarded+a)
  refine ⟨(exact_at _ _ _ _ _ _ _ _ ok (rated j) (free j) x).mpr ⟨all j,?_⟩,?_⟩
  · intro a _
    rw [Nat.sub_sub]
    exact ⟨_,(bound a).1⟩
  · intro a _ s loss
    obtain ⟨status,action,w,applied,_⟩ := (bound a).2.2
    refine ⟨v,status,action,proof,w,?_⟩
    dsimp only [loss,s]
    rw [Nat.sub_sub,applied]
    exact (bound a).1

/-- Без дополнительных ограничений на остатки можно выбрать наибольшее
допустимое присуждение. Видимое решение фиксирует выбор для всех дат. -/
theorem pairs_iff
    (accepted : ∀ j, load h terms f (requests j) = .ok (snap j,journal j)) (j₀ : I)
    (free : ∀ j, (requests j).observed = AwardArchive.unrestricted)
    (rated : ∀ j, Priced (view h (snap j)) (snap j).ledger.file t (prices j)) :
    let fits := fun j x => Outcome h f t (prices j) terms (requests j) (snap j) (journal j) x
    (∃ x, ∀ j, fits j x) ↔ ∀ j k, ∃ x, fits j x ∧ fits k x := by
  intro fits
  constructor
  · rintro ⟨x,all⟩ j k
    exact ⟨x,all j,all k⟩
  intro pairs
  have ok := fun j => loaded _ _ _ _ _ _ (accepted j)
  have eq := fun j => exact_at _ _ _ _ _ _ _ _ (ok j) (rated j) (free j)
  have base := fun j => AwardArchive.range_of_file h terms f (requests j) (snap j) (ok j).history
    ((facts_exact ..).mp (ok j).facts).2 (ok j).rangeOk
  by_cases seen : ∃ j doc, f.penalty = some doc ∧ (requests j).known.before doc.known = false
  · obtain ⟨j,doc,record,date⟩ := seen
    refine ⟨some doc.decision.awarded,fun k => ?_⟩
    obtain ⟨x,left,right⟩ := pairs j k
    rw [← ((base j x).mp ((eq j x).mp left).1).2 doc record date]
    exact right
  have sameRange (j : I) (x : Option Nat) : (snap j).range.admits x ↔ (AwardArchive.base h).admits x :=
    (base j x).trans ⟨And.left,fun w => ⟨w,fun doc e d => False.elim (seen ⟨j,doc,e,d⟩)⟩⟩
  cases span : AwardArchive.base h with
  | openMinimum =>
    refine ⟨none,fun j => (eq j none).mpr ⟨(sameRange j none).mpr ?_,?_⟩⟩
    · rw [span]; trivial
    · intro a e; contradiction
  | interval lo hi =>
    refine ⟨some hi,fun j => ?_⟩
    obtain ⟨x,left,_⟩ := pairs j j₀
    obtain ⟨mem,defined⟩ := (eq j x).mp left
    rw [sameRange,span] at mem
    cases x with
    | none => exact False.elim mem
    | some a =>
      change lo ≤ a ∧ a ≤ hi at mem
      refine (eq j _).mpr ⟨(sameRange j _).mpr ?_,?_⟩
      · rw [span]
        exact ⟨Nat.le_trans mem.1 mem.2,Nat.le_refl _⟩
      · rintro b e
        cases e
        obtain ⟨z,bound⟩ := defined a rfl
        exact ⟨_,shrink _ _ _ bound _ (Nat.sub_le_sub_left mem.2 _)⟩

private theorem split_loss (a l n i d : Nat) (small : n ≤ l-a) :
    let v := allocate ⟨a,n,l-a-n⟩ ⟨i,0,d⟩
    let pair := DefaultInterestConsistency.applyPayments (a,l-a) (i,d)
    pair.1 = v.interest ∧ pair.2 = v.penalty+v.damages := by
  intro v pair
  have first : pair.1 = v.interest := by
    simp only [pair,v,DefaultInterestConsistency.applyPayments,allocate]
    omega
  have total : v.total = (a+n+(l-a-n))-(i+0+d) := conservation ⟨a,n,l-a-n⟩ ⟨i,0,d⟩
  have sum : pair.1+pair.2 = (a+(l-a))-(i+d) := by
    simp only [pair,DefaultInterestConsistency.applyPayments]
    omega
  unfold AmountsDue.total at total
  exact ⟨first,by omega⟩

def history : DefaultInterestConsistency.History K P :=
  ⟨t.account,s.ledger.file,price.accrued,s.ledger.loss,
    rows.filter (fun row => row.credit matches .restored _),
    rows.filter (·.credit == .paidInterest395), rows.filter (·.credit == .paidDamages)⟩

/-- Проекция на два остатка § 4 при полном возмещении и без отдельной
оплаты неустойки. Сложение двух последних остатков — наша реконструкция. -/
theorem interest_projection (ok : Linked h terms f r s rows)
    (rated : Priced (view h s) s.ledger.file t price)
    (valid : (DefaultInterestConsistency.model K P).admissible
      ⟨history t price s rows,s.cut,s.known,()⟩)
    (unchanged : price.awarded = price.accrued.amount)
    (unpaid : sumCredits rows .paidPenalty = 0)
    (small : n ≤ s.ledger.loss.net-price.awarded) :
    ∃ v out, balances (view h s) s.ledger.file t n = .ok v ∧
      Witness (DefaultInterestConsistency.model K P) ⟨history t price s rows,s.cut,s.known,()⟩ out ∧
      out.interest = .ok v.interest ∧ out.damages = .ok (v.penalty+v.damages) := by
  obtain ⟨out,w⟩ := DefaultInterestConsistency.interest_realizable ⟨history t price s rows,s.cut,s.known,()⟩ valid
  have full : s.ledger.file.limit = .full := valid.2.2.2.2.2.2.2.2.2.1
  have noTerms : s.ledger.file.limitTerms = none := valid.2.2.2.2.2.2.2.2.2.2.1
  let z := s.ledger.loss.net-price.awarded-n
  have bound : measure s.ledger.file s.cut s.known z = .ok z := by
    apply same
    simp only [File.boundedDamages,noTerms,full]
    rfl
  refine ⟨allocate ⟨price.awarded,n,z⟩ (totals rows),out,
    (raw_iff _ _ _ _ _ _ _ _ _ ok rated _).mpr ⟨z,bound,rfl⟩,w,?_⟩
  have one (kind : Credit K) :
      sumCredits (rows.filter (fun row => row.credit == kind)) kind = sumCredits rows kind :=
    PerformanceInKind.CourtPayment.sumCredits_filter rows kind _ (by intro row _ e; simp [e])
  rw [w.1.1]
  change Except.ok (ε := DefaultInterest.Issue K) (DefaultInterestConsistency.applyPayments
      (price.accrued.amount,s.ledger.loss.net-price.accrued.amount)
      (sumCredits (rows.filter (·.credit == .paidInterest395)) .paidInterest395,
       sumCredits (rows.filter (·.credit == .paidDamages)) .paidDamages)).1 = _ ∧
    Except.ok (ε := DefaultInterest.Issue K) (DefaultInterestConsistency.applyPayments
      (price.accrued.amount,s.ledger.loss.net-price.accrued.amount)
      (sumCredits (rows.filter (·.credit == .paidInterest395)) .paidInterest395,
       sumCredits (rows.filter (·.credit == .paidDamages)) .paidDamages)).2 = _
  rw [one,one,← unchanged]
  simp only [totals,unpaid,Except.ok.injEq]
  exact split_loss price.awarded s.ledger.loss.net n (sumCredits rows .paidInterest395) (sumCredits rows .paidDamages) small

end Obligations.Audit.ResidualInterest
