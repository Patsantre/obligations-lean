import Audit.BookCoherenceFiling
namespace Obligations.Audit.BookCoherence.Filings
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity BookReadings BookFiling
variable {T : Type} (c : BookFiling.Case) (r : Profile)

def chart (n : Nat) := IdentityCompact.combine (refs c) (db c) (sheet c n) (raw c n)

theorem fits (b : History) (n : Nat) (ok : allowed (vary c b) n) (i : Tag) :
    IdentityCompact.satisfies (refs c) (db c) (assess b r) i (chart c n) := by
  obtain ⟨le,hi⟩ := ok
  obtain ⟨lo,cap⟩ := Nat.max_le.mp le
  have fit : min c.payment.cash n = credited c := by
    change credited c ≤ n at cap
    have top : n ≤ c.payment.afterDebtor := Nat.le_trans hi (Nat.min_le_left ..)
    unfold credited at *
    omega
  have amount : extendsReport (sheet c n) (limit c n) := by
    rintro (_|_|_|_) v h <;> simp [limit] at h <;> subst v <;> simp [sheet,fit]
  have excess : c.payment.cash - credited c = c.payment.cash - n := by omega
  have rest : extendsReport (sheet c n) (net c n) := by
    rintro (_|_|_|_) v h <;> simp [net] at h <;> subst v <;> simp [sheet,excess]
  have wf := (filing_read (vary c b) n).mpr ⟨lo,hi⟩
  intro _
  cases i with
  | repeatPayment =>
    refine ⟨split c,(payment_read c _).mpr rfl,(IdentityCompact.split ..).mpr ⟨?_,?_⟩⟩
    · change extendsReport (sheet c n) (allocation (split c))
      rintro (_|_|_|_) v h <;> first | exact Option.some.inj h | cases h
    · intro bad
      change true = false at bad
      cases bad
  | amount => exact ⟨n,wf,(IdentityCompact.split ..).mpr ⟨amount,fun _ => rfl⟩⟩
  | net => exact ⟨n,wf,(IdentityCompact.split ..).mpr ⟨rest,fun _ => rfl⟩⟩

theorem read (b : History) (o : IdentityCompact.Sheet (refs c) (db c))
    (ok : ∀ i, IdentityCompact.satisfies (refs c) (db c) (assess b r) i o) :
    allowed (vary c b) (o (.inl .filedAmount)) ∧
    o (.inr (index (refs c) .amount)) = some (o (.inl .filedAmount)) := by
  obtain ⟨x,wx,px⟩ := ok .repeatPayment rfl
  obtain ⟨n,wn,pn⟩ := ok .amount rfl
  change Surety.PaymentSplit at x
  change Nat at n
  have eq := (payment_read c x).mp wx
  subst x
  have pay := (IdentityCompact.split ..).mp px
  obtain ⟨amt,rawEq⟩ := (IdentityCompact.split ..).mp pn
  have a : o (.inl .credit) = credited c := pay.1 .credit _ rfl
  have d : o (.inl .credit) = min c.payment.cash n := amt .credit _ rfl
  have e : o (.inl .filedAmount) = n := amt .filedAmount _ rfl
  obtain ⟨lo,hi⟩ := (filing_read (vary c b) n).mp wn
  rw [e]
  exact ⟨⟨Nat.max_le.mpr ⟨lo,Nat.le_trans (Nat.le_of_eq (a.symm.trans d))
    (Nat.min_le_right ..)⟩,hi⟩,rawEq rfl⟩

end Obligations.Audit.BookCoherence.Filings
