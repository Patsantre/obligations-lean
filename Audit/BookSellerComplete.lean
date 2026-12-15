import Audit.BookSellerSpans
import Audit.BookSellerBill
namespace Obligations.Audit.BookSeller
open Surety BookFill BookFill.ChargeTests ClaimTransfer Warranty BookEarlySale
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000

open PersonalLiquidationConsistency (Sequence)

variable (d : Distribution) (paid : Bool) (x : Claim)

theorem sales (live : 0 < d.remaining.surety) : examinedSales d := by
  apply readSale
  apply everySale <;> unfold faceAmount <;> omega

theorem billExact (live : 0 < d.remaining.surety) (r : Recovery Unit) :
    bill d paid x = .ok r ↔ allowed paid x ∧ r = net paid x := by
  have reviews := (sales d live).2.2.2.2
  rw [← evalOk]
  cases paid
  · rw [unpaidEq d x reviews.1]
  · rw [paidEq d x reviews.2.1]

def firstFile : Records :=
  {records paid x with
    deal := provedIV.deal, version := (inspectSale d 0 paid none).version,
    buyer := "Ц", losses := [], restored := [], assessment := none}

def firstResult :=
  (inspectSale d 0 paid none).recovery (firstFile d paid x) endDate endDate = .ok ⟨some (),0,(),0⟩

theorem firstClean (live : 0 < d.remaining.surety) : firstResult d paid x := by
  have h : rulingAt d 0 paid none = .ok clean := by
    cases paid
    · exact (sales d live).1
    · exact (sales d live).2.2.2.2.2.2
  exact (BookCessionRisk.clean (inspectSale d 0 paid none) clean (firstFile d paid x)
    endDate endDate h rfl rfl rfl rfl rfl rfl rfl).1

def demands (r : Recovery Unit) :=
  ∃ duties, (inspectSale d 1 paid none).recoveryDuties (records paid x) endDate endDate = .ok duties ∧
    ∀ claimant respondent requested,
      ((∃ o, duties.1 = some o ∧ o.MatchesClaim claimant respondent requested) ↔
        ∃ item, r.returnItem = some item ∧ r.returnDue ≠ 0 ∧ claimant = "Ф" ∧
          respondent = "П" ∧ requested = .perform (item,r.returnDue)) ∧
      ((∃ o, duties.2 = some o ∧ o.MatchesClaim claimant respondent requested) ↔
        r.lossDue ≠ 0 ∧ claimant = "Ф" ∧ respondent = "П" ∧ requested = .perform (r.lossCurrency,r.lossDue))

def balanced (r : Recovery Unit) :=
  r.returnDue + x.returned = received paid ∧
  r.lossDue ≤ x.actual - x.usual ∧
  r.lossDue + x.compensated + x.overlap = x.actual - x.usual

theorem reconcile (ok : allowed paid x) : balanced paid x (net paid x) := by
  obtain ⟨h,_,j,k⟩ := ok
  exact ⟨Nat.sub_add_cancel j,Nat.le_trans (Nat.sub_le ..) (lossLimitedToAdditionalCost (cost x)),
    (congrArg (· + x.overlap) (Nat.sub_add_cancel k)).trans (Nat.sub_add_cancel h)⟩

def report (r : Recovery Unit) :=
  examinedSales d ∧ firstResult d paid x ∧ (priceAt paid).balance = some (400 - received paid) ∧
  bill d paid x = .ok r ∧ balanced paid x r ∧ demands d paid x r

theorem reportExact (live : 0 < d.remaining.surety) (r : Recovery Unit) :
    report d paid x r ↔ allowed paid x ∧ r = net paid x := by
  constructor
  · exact fun h => (billExact d paid x live r).mp h.2.2.2.1
  rintro ⟨ok,rfl⟩
  have read := (billExact d paid x live _).mpr ⟨ok,rfl⟩
  exact ⟨sales d live,firstClean d paid x live,(priceBalance paid).1,read,reconcile paid x ok,
    WarrantyClaims.claims_exact (inspectSale d 1 paid none) (records paid x) endDate endDate _ read⟩

variable (part objected intact yes : Bool) (seq : Sequence) (e : Edit) (cash k : Nat)
local notation "D" => allocation e cash
def joint (s : Stage) (result : Option (Recovery Unit)) :=
  supportedAward part objected intact yes seq e cash k s ∧
  if s = .absent then result = none else ∃ r, result = some r ∧ report D paid x r

theorem seller105 (valid : k ≤ 150) (s : Stage) (result : Option (Recovery Unit)) :
    joint paid x part objected intact yes seq e cash k s result ↔
      decideAward e cash k = some s ∧
      if s = .absent then result = none else allowed paid x ∧ result = some (net paid x) := by
  unfold joint
  rw [credit105 part objected intact yes seq e cash k valid]
  by_cases a : s = .absent
  · simp only [a,if_true]
  simp only [a,if_false]
  apply and_congr_right
  intro out
  have facts := out.2
  rw [if_neg a] at facts
  have lt := (document_iff e cash).mp facts.2.1
  have live : 0 < (D).remaining.surety := by rw [(amounts e cash).2.1]; omega
  simp only [reportExact D paid x live]
  constructor
  · rintro ⟨r,h,ok,rfl⟩
    exact ⟨ok,h⟩
  · exact fun h => ⟨_,h.2,h.1,rfl⟩

theorem uniqueSeller (valid : k ≤ 150) (ok : allowed paid x) :
    (∃ s result, joint paid x part objected intact yes seq e cash k s result ∧
      ∀ t other, joint paid x part objected intact yes seq e cash k t other → t = s ∧ other = result) ↔
      priced e := by
  constructor
  · rintro ⟨s,r,h,_⟩
    have source := (credit105 part objected intact yes seq e cash k valid s).mpr h.1
    apply (unique105Award part objected intact yes seq e cash k valid).mp
    refine ⟨s,h.1,fun t u => ?_⟩
    exact Option.some.inj (((credit105 part objected intact yes seq e cash k valid t).mpr u).symm.trans source)
  intro price
  obtain ⟨s,h,only⟩ := (unique105Award part objected intact yes seq e cash k valid).mpr price
  have eq := (credit105 part objected intact yes seq e cash k valid s).mpr h
  refine ⟨s,if s = .absent then none else some (net paid x),?_,?_⟩
  · rw [seller105 _ _ _ _ _ _ _ _ _ _ valid]
    split <;> simp_all only [eq,ok,if_true,if_false,and_self]
  intro t other entry
  have same := only t entry.1
  subst t
  have r := ((seller105 _ _ _ _ _ _ _ _ _ _ valid s other).mp entry).2
  refine ⟨rfl,?_⟩
  split <;> split at r <;> first | contradiction | exact r | exact r.2

end Obligations.Audit.BookSeller
