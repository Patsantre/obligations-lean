import Audit.BookWorkRemedies
import Audit.CoverPriceConsistency

namespace Obligations.Audit.BookWork
open Consistency Composition Damages Cover

/-- Отдельные реконструкции. В последних двух договор прекращён
из-за нарушения. В третьей замещающей сделки нет. -/
inductive Remedy where
  | expense | deal | current
  deriving DecidableEq

variable {P : Type} [DecidableEq P]
variable (file : BookElection.File P) (contract : String) (h : BookElection.Hearing file)
variable (i : Incident file) (q : Quote file) (spot : Nat)

def coverAt (deal : Bool) : Assessment (CoverPriceConsistency.History String P) Unit :=
  let x := order file contract h i q
  ⟨⟨x.breach,x.lot,x.provider,x.id,if deal then 1 else 0,q.fee,spot,x.ordered⟩,
    x.ordered,x.ordered,()⟩

def lossBy (method : Remedy) : Nat := match method with
  | .expense => expense file q
  | .deal => q.fee - file.amount
  | .current => spot - file.amount

def comparisons :=
  ∃ a b, Witness (CoverPriceConsistency.model String P) (coverAt file contract h i q spot true) a ∧
    Witness (CoverPriceConsistency.model String P) (coverAt file contract h i q spot false) b ∧
    a .current = .error .replacementExists ∧
    (∀ useSpot, a (.deals useSpot) =
      .ok ⟨1,1,0,file.amount,q.fee,0,lossBy file q spot .deal,0⟩) ∧
    b .current = .ok ⟨1,0,1,file.amount,spot,0,lossBy file q spot .current,0⟩ ∧
    b (.deals true) = b .current ∧ b (.deals false) = .ok ⟨1,0,0,0,0,0,0,0⟩

theorem cover_read (later : file.requested < h.day)
    (same : (result file contract i).claim = ref file contract)
    (liable : liability file contract i = .liable) :
    comparisons file contract h i q spot := by
  have valid (d : Bool) : (CoverPriceConsistency.model String P).admissible
      (coverAt file contract h i q spot d) := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,Nat.zero_lt_one⟩
    all_goals simp [coverAt,order,breach,same,ref,moment,beforeHearing,Surety.Moment.before,
      q.independent.1,q.independent.2,Breach.liability,liable] <;> try omega
    cases d <;> decide
  obtain ⟨a,wa⟩ := CoverPriceConsistency.cover_realizable _ (valid true)
  obtain ⟨b,wb⟩ := CoverPriceConsistency.cover_realizable _ (valid false)
  refine ⟨a,b,wa,wb,?_,?_,?_,?_,?_⟩
  · rw [wa.1.1]; rfl
  · intro useSpot
    rw [wa.1.1]
    cases useSpot <;> change Except.ok (Result.mk 1 1 0 (1*file.amount) (1*q.fee + 0*spot) 0
      ((1*q.fee + 0*spot) - 1*file.amount) 0) = _ <;> simp [lossBy]
  · rw [wb.1.1]
    change Except.ok (Result.mk 1 0 1 (1*file.amount) (0*q.fee + 1*spot) 0
      ((0*q.fee + 1*spot) - 1*file.amount) 0) = _
    simp [lossBy]
  · rw [wb.1.1]; rfl
  · rw [wb.1.1]
    change Except.ok (Result.mk 1 0 0 (0*file.amount) (0*q.fee + 0*spot) 0
      ((0*q.fee + 0*spot) - 0*file.amount) 0) = _
    simp

end Obligations.Audit.BookWork
