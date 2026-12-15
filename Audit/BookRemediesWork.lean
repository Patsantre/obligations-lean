import Audit.BookRemediesGoods
namespace Obligations.Audit.BookRemedies
open ChoiceOfPerformance Consistency Composition

/- С. 31. Казус после требования заказчика безвозмездно устранить недостатки.
Сумма вызванных просрочкой убытков задана и не вычисляется из факта замены. -/
inductive Work where
  | original | correct | redo
  deriving DecidableEq

def terms : Facultative (Content Work) :=
  ⟨.perform .correct,.perform .redo,by intro h; cases h⟩

structure File where
  claimForCorrection : Bool
  actor : Holder
  tender : Content Work
  proper : Bool
  loss : Nat
  paid : Nat

def offered (f : File) :=
  f.claimForCorrection = true ∧ f.actor = .debtor ∧ f.proper = true ∧
  MustAcceptAsSubstitute terms .properSubstituteTenderedByDebtor f.tender

def demand (f : File) (asked : Content Work) :=
  f.claimForCorrection = true ∧ DemandUnder320_1 terms .nothingBegunAtDeadline asked

theorem redo_exact (f : File) :
    offered f ↔ f.claimForCorrection = true ∧ f.actor = .debtor ∧ f.proper = true ∧
      f.tender = .perform .redo := by
  simp [offered,MustAcceptAsSubstitute,terms]

theorem never_compel (f : File) : ¬ demand f (.perform .redo) := by
  simp [demand,DemandUnder320_1,terms]

/-- Наблюдаемые последствия надлежащего предложения. Принятие предложения
и фактическое исполнение по отдельности. -/
structure Account where
  accept : Bool
  lossDue : Option Nat
  credited : Nat

def account (f : File) : Account :=
  if f.claimForCorrection && f.actor == .debtor && f.proper && f.tender == terms.substitute
  then ⟨true,some (f.loss - f.paid),min f.paid f.loss⟩
  else ⟨false,none,0⟩

theorem account_exact (f : File) :
    (account f).accept = true ↔ offered f := by
  simp [account,redo_exact,terms]
  split <;> simp_all

theorem conserved (f : File) (h : offered f) :
    (account f).lossDue = some (f.loss - f.paid) ∧
      (account f).credited = min f.paid f.loss ∧
      (account f).credited + ((account f).lossDue.getD 0) = f.loss := by
  obtain ⟨c,a,p,e⟩ := (redo_exact f).mp h
  simp [account,c,a,p,e,terms]
  omega

theorem no_posting (f : File) (off : ¬ offered f) :
    (account f).lossDue = none ∧ (account f).credited = 0 := by
  have ne := mt (account_exact f).mp off
  unfold account at ne ⊢
  split <;> simp_all

theorem settled (f : File) :
    (account f).lossDue = some 0 ↔ offered f ∧ f.loss ≤ f.paid := by
  by_cases h : offered f
  · rw [(conserved _ h).1]
    simp [h]; omega
  simp [(no_posting _ h).1,h]

open FacultativeTiming
def dated (f : File) (day : Nat) : SubstituteTender (Content Work) :=
  ⟨f.tender,day,none,by intro d e; cases e⟩

theorem dated_offer (f : File) (day : Nat) (claim : f.claimForCorrection = true)
    (actor : f.actor = .debtor) (proper : f.proper = true) :
    offered f ↔ MustTakeAt terms day day false .pending (dated f day) day := by
  rw [mustTakeAt_iff,redo_exact]
  simp [claim,actor,proper,mayTender,dated,terms]
  intro _; rfl

end Obligations.Audit.BookRemedies
