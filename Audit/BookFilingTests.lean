import Audit.BookFilingPins
namespace Obligations.Audit.BookFiling
open Consistency Composition Paragraphs RegistryIdentity BookReadings SuretyConsistency
open Surety (Moment PaymentSplit splitPayment)

variable (c : Case) (r : Profile)

theorem one_field (short : c.upper + c.concurrent < credited c) :
    ¬ IdentityCompact.window (refs c) (book c) (assess (input c) r)
      [.repeatPayment,.amount] [.credit] := by
  rintro ⟨o,all⟩
  obtain ⟨x,h,p⟩ := all .repeatPayment (.head _) rfl
  obtain ⟨y,k,q⟩ := all .amount (.tail _ (.head _)) rfl
  change PaymentSplit at x
  change Nat at y
  have eq := (payment_read c x).mp h
  subst x
  have cap := ((filing_read c y).mp k).2
  have one : o (.inl .credit) = credited c :=
    p _ _ (by simp [IdentityCompact.thin,IdentityCompact.recordAt]; rfl)
  have two : o (.inl .credit) = min c.payment.cash y :=
    q _ _ (by simp [IdentityCompact.thin,IdentityCompact.recordAt]; rfl)
  have bad : credited c = min c.payment.cash y := one.symm.trans two
  unfold high at cap
  omega

theorem uncertain_iff :
    (∃ o p, possible c r o ∧ possible c r p ∧ o .remaining ≠ p .remaining) ↔
      max (low c) c.payment.cash < high c := by
  constructor
  · rintro ⟨o,p,ho,hp,ne⟩
    obtain ⟨m,⟨lm,hm⟩,rfl⟩ := extract c r o ho
    obtain ⟨n,⟨ln,hn⟩,rfl⟩ := extract c r p hp
    simp only [sheet] at ne
    omega
  · intro gap
    let m := max (low c) c.payment.cash
    have le : max (low c) (credited c) ≤ m := by dsimp [m,credited]; omega
    refine ⟨_,_,build c r m ⟨le,Nat.le_of_lt gap⟩,
      build c r (high c) ⟨Nat.le_trans le (Nat.le_of_lt gap),Nat.le_refl _⟩,?_⟩
    simp only [sheet,m]
    omega

def sample (cash : Nat) : Case :=
  ⟨⟨cash,11,8⟩,show 8 ≤ 11 by decide,2,5,0,by decide,⟨7,0⟩,⟨8,0⟩,rfl⟩

theorem hidden :
    BookPins.agrees (refs (sample 6)) (book (sample 6)) (assess (input (sample 6)) sarbash) ∧
    ¬ BookPins.choices (refs (sample 6)) (book (sample 6)) (assess (input (sample 6)) sarbash) := by
  have same := range_open (sample 6) sarbash (by decide)
  refine ⟨same,fun solutions => ?_⟩
  have hit := (BookPins.reduced _ _ _ (fun _ => True) (valid (sample 6) sarbash)).mpr ⟨same,solutions⟩
  have bad := (certificate_exact (sample 6) sarbash).mp
    ((BookPins.certificate_iff _ _ _ (fun _ => True) (fun _ => 0) (valid (sample 6) sarbash)).mpr hit)
  exact (show ¬ 6 ≤ 5 by decide) bad

example : ∀ n, allowed (sample 4) n ↔ n = 4 ∨ n = 5 := by
  intro n
  change 4 ≤ n ∧ n ≤ 5 ↔ _
  omega

example : ∃ o p, possible (sample 4) sarbash o ∧ possible (sample 4) sarbash p ∧
    o .remaining ≠ p .remaining := (uncertain_iff ..).mpr (by decide)

example : ∀ o, possible (sample 5) sarbash o ↔ o = sheet (sample 5) 5 := by
  intro o
  rw [range_exact]
  constructor
  · rintro ⟨n,h,rfl⟩
    change 5 ≤ n ∧ n ≤ 5 at h
    rw [Nat.le_antisymm h.2 h.1]
  · exact fun eq => ⟨5,⟨Nat.le_refl _,Nat.le_refl _⟩,eq⟩

end Obligations.Audit.BookFiling
