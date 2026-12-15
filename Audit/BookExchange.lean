import Audit.BookClaimants
import Audit.ReciprocalConsistency

namespace Obligations.Audit.BookExchange
open Consistency Composition ReciprocalPerformance
private theorem open_day (d : Nat) : PerformanceTerm.Calendar.lastDay {} d = d := by
  obtain ⟨low,_,early⟩ := PerformanceTerm.Calendar.firstOpenAtOrAfter {} d
  by_cases lt : d < PerformanceTerm.Calendar.lastDay {} d
  · have bad := early d (Nat.le_refl _) lt
    contradiction
  · omega

variable {P : Type} (l : BookDeposit.Ledger P) (positive : 0 < l.price)

def exchange : Exchange P (SaleAct Unit) :=
  ⟨l.seller,l.buyer,1,l.price,by decide,positive,fun _ => .transferOwnership (),.pay⟩

def terms : Terms :=
  {deadline := fun _ => .agreed (.fixed ⟨l.cut.day,l.cut.day,Nat.le_refl _⟩)}

variable (paid day : Nat)

/-- Проекция на один срез. Строка покупателя уже учитывает возвраты. -/
def journal : Journal := [⟨.provider,l.cut.day,1⟩,⟨.customer,l.cut.day,paid⟩]

def assessment : Assessment (ReciprocalConsistency.History P (SaleAct Unit)) Unit :=
  ⟨⟨exchange l positive,terms l,journal l paid,.provider,none⟩,⟨day,0⟩,⟨day,0⟩,()⟩

def claim (q : Nat) :=
  suit (exchange l positive) (terms l) (journal l paid) .provider q day none {} =
    .ok (.passes328 (Obligation.mk l.buyer l.seller (.perform (SaleAct.pay q))))

def law (balance : Nat) :=
  ∃ result, Witness ReciprocalConsistency.model (assessment l positive paid day) result ∧
    ∀ q, (claim l positive paid day q ↔ result q) ∧ (result q ↔ 0 < q ∧ q ≤ balance)

theorem read (balance : Nat) (mature : l.cut.day ≤ day) (total : paid + balance = l.price) :
    law l positive paid day balance := by
  have good : ReciprocalConsistency.model.admissible (assessment l positive paid day) := by
    refine ⟨by simp [assessment,Surety.Moment.before],rfl,(PerformanceTerm.Window.mk l.cut.day l.cut.day (Nat.le_refl _)).extendEnd {},rfl,?_⟩
    change PerformanceTerm.Calendar.lastDay {} l.cut.day ≤ day
    rw [open_day]
    exact mature
  obtain ⟨result,w⟩ := ReciprocalConsistency.reciprocal_realizable _ good
  refine ⟨result,w,fun q => ⟨?_,?_⟩⟩
  · by_cases pass : claim l positive paid day q
    · have h : true = true ↔ result q := w.2 () q true (iff_of_true rfl pass)
      exact iff_of_true pass (h.mp rfl)
    · have h : false = true ↔ result q := w.2 () q false (iff_of_false (by decide) pass)
      exact iff_of_false pass (fun yes => Bool.noConfusion (h.mpr yes))
  · have h := w.1 q
    change result q ↔ 0 < q ∧ ∃ shield : Nat, (Except.ok 0 : Except Issue Nat) = .ok shield ∧
      q + shield ≤ remaining (exchange l positive) (journal l paid) .customer day ∧
      (false = true ∨
        supplied (exchange l positive) (journal l paid) .customer day + q ≤
        supplied (exchange l positive) (journal l paid) .provider day * l.price) at h
    rw [h]
    simp [remaining,supplied,journal,Exchange.total,exchange,mature]
    omega

end Obligations.Audit.BookExchange
