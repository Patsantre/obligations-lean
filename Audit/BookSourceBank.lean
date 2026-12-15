import Audit.BookSourceScope
import Audit.BookBankGapBounds
namespace Obligations.Audit.BookAnswers
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity LocalVariants BookReadings
open BookBankGap
open IndependentGuarantee.BeneficiaryLiability (Shares)
variable (c : Case) (obs : Option Int) (r : Profile)
  (z : Ledger (refs c) (plan c obs)) (hz : realized (refs c) (plan c obs) (input c) r z)

theorem bank_unchanged (s : Shares) (v : Nat × Nat)
    (hs : z (index (refs c) false) s) (hv : z (index (refs c) true) v) :
    links (refs c) (plan c obs) (input c) r z (sheet s v) ↔ matchesReport obs s v := by
  obtain ⟨x,wx,ex⟩ := hz (index (refs c) false) ⟨_,rfl,rfl⟩
  obtain ⟨y,wy,ey⟩ := hz (index (refs c) true) ⟨_,rfl,rfl⟩
  rw [ex] at hs
  rw [ey] at hv
  change x = s at hs
  change y = v at hv
  subst x
  subst y
  constructor
  · intro fit delta eq
    have pay : (s.bank : Int) = delta + v.2 := fit true rfl v (by rw [ey]; rfl) wy .bank _
      (show liability obs v .bank = _ from by simp [liability,eq])
    omega
  intro matchOK
  rintro (_|_) _ a mem _
  · rw [ex] at mem
    change s = a at mem
    subst a
    rintro (_|_|_|_|_) u h <;> first | exact Option.some.inj h | cases h
  · rw [ey] at mem
    change v = a at mem
    subst a
    change extendsReport _ (liability obs v)
    rintro (_|_|_|_|_) u h
    · cases e : obs with
      | none => simp [liability,e] at h
      | some delta =>
        have yes := matchOK delta e
        simp [liability,e] at h
        simp [sheet]
        omega
    all_goals first | exact Option.some.inj h | cases h

theorem bank_any (delta : Int) (a : Ledger (refs c) (plan c (some delta)))
    (ha : realized (refs c) (plan c (some delta)) (input c) r a) :
    extendible (refs c) (plan c (some delta)) (input c) r a ↔ passes c delta = true := by
  rw [test_exact c delta r,works_exact (refs c) (plan c (some delta))]
  exact ⟨fun h t e => by
    subst t
    have ok := BookBankGap.valid c (some delta) r
    exact ⟨ok,⟨a,ha⟩,fun y hy => (any_start _ _ _ _ ok y hy).mpr
      ((any_start _ _ _ _ ok a ha).mp h)⟩,fun h => (h _ rfl).2.2 a ha⟩

end Obligations.Audit.BookAnswers
