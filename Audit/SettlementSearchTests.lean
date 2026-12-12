import Audit.SettlementReview

namespace Obligations.Audit.SettlementSearchTests
open SettlementReview SettlementPaths Consistency

def date : Date := ⟨(),⟨12,0⟩,⟨14,0⟩,()⟩

def penalty (amount floor : Nat) : PenaltyConsistency.CourtHistory :=
  ⟨⟨.contract,amount⟩,{debtor := .other,courtRaisedAndDiscussed := true,clearlyDisproportionate := true},floor⟩

def penny := Record.award (penalty 1 0) .bookGap
def losses := Record.loss ⟨⟨4,2,1⟩,5,none⟩
def charge := Record.charge ⟨100,0,0,some 60,.unresolved,10⟩
def filed := Record.filed ⟨9,4,6,1⟩

theorem boundary :
    review penny 0 1 date = .minimumGap ∧
    review penny 1 1 date = .minimumGap ∧
    review (.award (penalty 1 0) .keepMinimum) 1 1 date = .posted 1 0 0 ∧
    review (.award (penalty 0 0) .bookGap) 0 1 date = .posted 0 0 1 ∧
    review (.award (penalty 5 2) .bookGap) 1 1 date = .excluded ∧
    review (.award (penalty 5 2) .bookGap) 4 6 date = .posted 4 0 2 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem open_only :
    JointlyRealizable (assessmentModel penny 1 none) ∧
    ∀ n, ¬ JointlyRealizable (assessmentModel penny 1 (some n)) := by
  have ok := (eligible_iff penny date).mp rfl
  refine ⟨(open_iff _ _ _ ok).mpr rfl,?_⟩
  intro n
  rw [assessed_iff _ _ _ _ ok,missing_excludes penny n rfl]
  decide

theorem bounds :
    review filed 7 3 date = .posted 3 4 0 ∧
    review filed 8 3 date = .excluded ∧
    review (.filed ⟨9,6,4,1⟩) 6 3 date = .invalid ∧
    review losses 1 2 date = .excluded ∧
    review losses 2 3 date = .posted 2 0 1 ∧
    review (.loss ⟨⟨4,2,1⟩,5,some ⟨3,1,1⟩⟩) 2 3 date = .excluded ∧
    review (.loss ⟨⟨4,2,1⟩,5,some ⟨3,2,1⟩⟩) 3 3 date = .invalid ∧
    review charge 50 10 date = .posted 10 40 0 ∧
    review charge 70 10 date = .excluded ∧
    review charge 90 10 date = .posted 10 80 0 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem large :
    review (.loss ⟨⟨1000000000,200000000,100000000⟩,900000000,none⟩)
      600000000 100000000 date = .posted 100000000 500000000 0 := by decide

def slow (r : Record) (x : Nat) := run (basis r) x 3 date rfl

theorem real_search :
    slow losses 2 = true ∧ slow losses 1 = false ∧ slow filed 7 = true ∧
    slow (.award (penalty 5 2) .bookGap) 1 = false ∧ slow charge 70 = false := by
  have eq (r n) (h : eligible r date = true) : slow r n = fits r n :=
    (search_exact r n 3 date ((eligible_iff ..).mp h)).symm
  exact ⟨eq _ _ rfl,eq _ _ rfl,eq _ _ rfl,eq _ _ rfl,eq _ _ rfl⟩

end Obligations.Audit.SettlementSearchTests
