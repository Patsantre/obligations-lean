import Audit.BookPositiveConsequence
namespace Obligations.Audit.BookPositive
open BookFill BookFill.Intake BookReadings AssignedSetoff
open Surety (Moment)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
variable {P B T : Type} [DecidableEq P] [DecidableEq B] [DecidableEq T]
open Consistency Composition BookSetoffIntake

def revise (f : Finale P) (a : File P) :=
  {f with book := a.book, notice := a.notice, assignment := a.result}

def patch (old : FinalAnswers P) (a : File P) : FinalAnswers P
  | .posting => a.result.ledger
  | .bar => a.result.ledger.entries
  | .assigned => (a.result.applied,a.result.holderRemaining)
  | i => old i

variable (f : Finale P) (a : File P) (e : Evidence P T) (t : Terms)
  (old : FinalAnswers P)

theorem preserve (i : FinalKey) (p : i ≠ .posting) (b : i ≠ .bar) (u : i ≠ .assigned) :
    patch old a i = old i := by cases i <;> first | rfl | contradiction

theorem transferred (valid : finalSolved f t sarbash old)
    (auth : supported (revise f a) e) :
    solves (revise f a) e t (patch old a) := by
  have ex := (execution_exact ..).mpr auth
  refine ⟨ex,?_,rfl,rfl,?_⟩
  · intro i ordinary
    cases i <;> first | exact valid _ | exact False.elim (ordinary.1 rfl) |
      exact False.elim (ordinary.2 rfl) | skip
    exact (BookSetoffNotice.exact_answer a.result f.date _).mpr rfl
  intro expired
  obtain ⟨cut,date,w⟩ := auth
  have nil := (BookSetoffProof.clean _ _ date ((BookSetoffProof.reviewed _ _ date).mp w)
    (fun clear => Bool.noConfusion (Option.some.inj (clear.symm.trans expired)))).1
  obtain ⟨rows,hw⟩ := SetoffAmountConsistency.barred_realizable
    (⟨(a.book,a.notice),f.date,f.date,()⟩ : Assessment _ Unit) expired
  have eq : rows = a.result.ledger.entries := (show rows = [] from hw.1).trans nil.symm
  subst rows
  exact hw

theorem balanced_after (till : Till P B) (work : (workBlock P).values)
    (cash : (tillBlock till).values) (before : finalBalance f till work cash old)
    (same : a.result.retained = f.assignment.retained) :
    finalBalance (revise f a) till work cash (patch old a) := by
  obtain ⟨h,i,j,k,l,_⟩ := before
  exact ⟨h,i,j,k,same.trans l,by
    change (cash .payer).sellerPrincipal + a.result.holderRemaining + a.result.applied =
      a.result.retained + a.result.holderBefore
    rw [← l,← same]
    exact sharesAfterSetoff _⟩
end Obligations.Audit.BookPositive
