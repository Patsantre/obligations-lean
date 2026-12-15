import Audit.BookBankGapBounds
import Audit.BookBankPosition
namespace Obligations.Audit.BookBankGap
open Consistency Composition Paragraphs RegistryIdentity BookReadings
open IndependentGuarantee.BeneficiaryLiability (Shares)
open GuaranteeResponseConsistency.Liability
open Surety (Moment)

open IndependentGuarantee GuarantorLiability BookBank
variable {P : Type} [DecidableEq P]
variable (l : Ledger P) (v : Award String P) (loss : Nat) (proved : Option Shares)

def fromLedger (limitLoss : loss ≤ l.contract.paid)
    (ok : ∀ s, proved = some s → GuaranteeLossConsistency.feasible (pockets l) loss s) : Case :=
  ⟨(lossCase l loss proved).history,(liabilityCase l v).history,finalDay l,finalDay l,
    by simp [Moment.before],by
      refine ⟨?_,ok⟩
      have paid := (covered l).2.1
      change loss ≤ borne l + reimburse l + 0
      omega⟩

theorem ledger_range (own : BookBank.separate l v) (delta : Int) (r : Profile)
    (limitLoss : loss ≤ l.contract.paid)
    (ok : ∀ s, proved = some s → GuaranteeLossConsistency.feasible (pockets l) loss s)
    (o : Field → Int) :
    possible (fromLedger l v loss proved limitLoss ok) (some delta) r o ↔
      ∃ s, Witness GuaranteeLossConsistency.model (lossCase l loss proved) s ∧
        s.bank + s.principal = loss ∧ s.surety = 0 ∧
        (s.bank : Int) - v.grossLiability = delta ∧
        o = sheet s (v.grossLiability,v.grossLiability) := by
  let c := fromLedger l v loss proved limitLoss ok
  have fixed (u : Bool) : result c u = (v.grossLiability,v.grossLiability) := by
    cases u <;> simp [result,gross,cap,full,c,fromLedger,liabilityCase,own.2.2.1,own.2.2.2.1]
  rw [range_exact]
  constructor
  · rintro ⟨s,w,⟨hs,hv,matchEq⟩,eq⟩
    obtain ⟨u,rfl⟩ := (endpoints c w).mp hv
    have same := matchEq delta rfl
    change (s.bank : Int) - (result c u).2 = delta at same
    change o = sheet s (result c u) at eq
    rw [fixed] at same eq
    have total : s.bank + s.principal + s.surety = loss := hs.1.1
    have zero : s.surety ≤ 0 := hs.1.2.2.2
    exact ⟨s,GuaranteeLossConsistency.loss_witness _ c.admissible s hs,by omega,by omega,same,eq⟩
  · rintro ⟨s,w,_,_,same,rfl⟩
    exact ⟨s,_,⟨w.1,(charge_read l v own).1,by intro d h; cases h; exact same⟩,rfl⟩

theorem ledger_unique (own : BookBank.separate l v) (delta : Int) (r : Profile)
    (limitLoss : loss ≤ l.contract.paid)
    (ok : ∀ s, proved = some s → GuaranteeLossConsistency.feasible (pockets l) loss s)
    (o p : Field → Int)
    (x : possible (fromLedger l v loss proved limitLoss ok) (some delta) r o)
    (y : possible (fromLedger l v loss proved limitLoss ok) (some delta) r p) : o = p := by
  obtain ⟨s,_,ts,zs,ds,rfl⟩ := (ledger_range l v loss proved own delta r limitLoss ok o).mp x
  obtain ⟨t,_,tt,zt,dt,rfl⟩ := (ledger_range l v loss proved own delta r limitLoss ok p).mp y
  have eq : s = t := by
    cases s; cases t
    simp only [Shares.mk.injEq] at *
    omega
  rw [eq]

end Obligations.Audit.BookBankGap
