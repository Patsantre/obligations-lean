import Audit.BookChronologyJoint
namespace Obligations.Audit.BookChronology
open Surety Security Consistency Composition SuretyConsistency
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]
variable (p : ConsecutivePayments Id Party) (out : PostedPayments Id Party)

open BookReadings
variable (a b : Nat) (cut : Moment) (day : Nat) (xs : List (Filing Id Party)) (amount : Nat)

def stages (t : State) : Stages :=
  ⟨pair p a b,evidence cut day amount t,out.file.journal.getLast?.map (·.amount)⟩

theorem computed (run : p.post = .ok out)
    (before : due p p.opening = .ok a) (after : due p (first p) = .ok b) :
    out = finish p (splitPayment p.suretyPayment.amount a b) := by
  obtain ⟨_,u,v,hu,hv,eq⟩ := posted p out run
  rw [before] at hu
  rw [after] at hv
  cases hu
  cases hv
  exact eq

theorem same_entry (run : p.post = .ok out)
    (before : due p p.opening = .ok a) (after : due p (first p) = .ok b) (t : State) :
    let s := stages p out a b cut day amount t
    s.last = some (split s).creditedFromSurety ∧ split s = out.toPaymentSplit := by
  rw [computed p out a b run before after]
  dsimp only [stages,finish]
  rw [List.getLast?_concat]
  exact ⟨rfl,rfl⟩

theorem actual_range (run : p.post = .ok out)
    (before : due p p.opening = .ok a) (after : due p (first p) = .ok b)
    (ordered : b ≤ a) (t : State) (r : Profile) (o : Sheet) :
    possible (stages p out a b cut day amount t) r o ↔
      ∃ n, (lo amount t ≤ n ∧ n ≤ hi amount t) ∧ o = sheet out.toPaymentSplit n := by
  let s := stages p out a b cut day amount t
  obtain ⟨last,same⟩ := same_entry p out a b cut day amount run before after t
  have det (x) (w : Witness repeatModel s.payment x) : x = split s :=
    (repeat_iff s.payment.history ordered x).mp w.1
  rw [range_exact]
  constructor
  · rintro ⟨x,n,w,v,_,rfl⟩
    exact ⟨n,(range cut day amount t n).mp v,by rw [det x w,same]⟩
  rintro ⟨n,h,rfl⟩
  obtain ⟨x,w⟩ := repeat_realizable s.payment ordered
  have eq := det x w
  exact ⟨x,n,w,(range cut day amount t n).mpr h,eq.symm ▸ last,by rw [eq,same]⟩

theorem joint (run : p.post = .ok out)
    (before : due p p.opening = .ok a) (after : due p (first p) = .ok b)
    (ordered : b ≤ a) (sequence : p.suretyPayment.day ≤ cut.day) (ended : cut.day ≤ day)
    (balance : out.file.collectiblePrincipal day p.demand none p.imputation = .ok amount) :
    ∃ t, scan out.file cut day xs ⟨0,0,0⟩ = .ok t ∧
      let s := stages p out a b cut day amount t
      let claims := creditorClaims out.file day (.debtorLiquidated cut) xs p.demand none p.imputation
      s.payment.cut.day ≤ s.filing.cut.day ∧
      (∀ r, works (refs s) (plan s) (fun u => u = input s) r) ∧
      (∀ r o, possible s r o ↔
        ∃ n, (lo amount t ≤ n ∧ n ≤ hi amount t) ∧ o = sheet out.toPaymentSplit n) ∧
      claims = decision out.file amount t ∧
      ((∃ err, claims = .error err) ↔ filingModel.gap s.filing ()) := by
  obtain ⟨t,seen,ord⟩ := scanned out.file cut day xs ⟨0,0,0⟩ (Nat.le_refl _)
  have exactClaims := decision_exact out.file cut day xs amount p.demand p.imputation
    (posted p out run).1 ended balance t seen
  refine ⟨t,seen,sequence,fun r => (certified (stages p out a b cut day amount t) r ordered ord).mpr
    (same_entry p out a b cut day amount run before after t).1,
    actual_range p out a b cut day amount run before after ordered t,exactClaims,?_⟩
  rw [exactClaims]
  exact error_exact out.file cut day amount t ord

end Obligations.Audit.BookChronology
