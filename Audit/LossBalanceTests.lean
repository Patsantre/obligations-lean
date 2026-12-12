import Audit.LossBalances

namespace Obligations.Audit.LossBalanceTests
open Consistency Composition BalanceHistory LossBalances SharedBalances
open IndependentGuarantee.BeneficiaryLiability GuaranteeLossConsistency

def book : File Payee :=
  [⟨⟨⟨9,0⟩,.surety⟩,3,2⟩,⟨⟨⟨8,0⟩,.principal⟩,2,1⟩,
   ⟨⟨⟨7,0⟩,.bank⟩,1,5⟩,⟨⟨⟨7,0⟩,.bank⟩,1,5⟩]

def caseAt (s : Option Shares) : Assessment GuaranteeLossConsistency.History Unit :=
  ⟨⟨⟨4,4,4⟩,6,s⟩,⟨8,0⟩,⟨9,0⟩,()⟩

def possible (x : Shares) := ∃ ys, Witness (timeline [] book) (caseAt none) (x,ys)

theorem ok : (timeline [] book).admissible (caseAt none) :=
  ⟨⟨by decide,by simp [caseAt]⟩,rfl,
    (DocumentArchive.check_iff [] book ⟨8,0⟩).mp (by decide)⟩

theorem three :
    possible ⟨3,3,0⟩ ∧ possible ⟨3,0,3⟩ ∧ possible ⟨0,3,3⟩ ∧ ¬ possible ⟨3,3,3⟩ := by
  simp only [possible,LossBalances.exact [] book _ ok]
  simp [caseAt,feasible,Shares.total]

theorem gap_kept : (timeline [] book).gap (caseAt none) () := by
  obtain ⟨u,l⟩ := three.1
  obtain ⟨v,r⟩ := three.2.1
  exact (LossBalances.gap [] book _ ok).mpr ⟨_,_,u,v,l,r,by decide⟩

theorem evidence :
    ¬ ∃ ys, Witness (timeline [] book) (caseAt (some ⟨3,3,0⟩)) (⟨3,0,3⟩,ys) := by
  rintro ⟨ys,w⟩
  have e : (⟨3,3,0⟩ : Shares) = ⟨3,0,3⟩ := w.1.1.2 _ rfl
  contradiction

theorem excess :
    ∃ ys, Witness (timeline [] book) (caseAt none) (⟨3,3,0⟩,ys) ∧
      totalAt ys ⟨8,0⟩ .credited = 4 ∧ totalAt ys ⟨8,0⟩ .closing = 2 ∧
      totalAt ys ⟨8,0⟩ .excess = 2 ∧ ys .surety ⟨9,0⟩ .closing = none := by
  obtain ⟨ys,w⟩ := three.1
  have eq : ys = rows book portion ⟨3,3,0⟩ (caseAt none) := w.1.2.1
  subst ys
  exact ⟨_,w,rfl,rfl,rfl,rfl⟩

end Obligations.Audit.LossBalanceTests
