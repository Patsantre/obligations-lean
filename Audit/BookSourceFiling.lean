import Audit.BookSourceTests
import Audit.BookFilingCases
namespace Obligations.Audit.BookAnswers
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity LocalVariants BookReadings
open BookFiling SuretyConsistency

variable (c : Case) (r : Profile) (z : Ledger (refs c) (plan c))
  (hz : realized (refs c) (plan c) (input c) r z)

theorem read_amount : ∃ n : Nat, Witness filingModel (filed c) n ∧
    ∀ x : Nat, z (index (refs c) .amount) x ↔ n = x := by
  obtain ⟨n,w,e⟩ := hz (index (refs c) .amount) ⟨_,rfl,rfl⟩
  refine ⟨n,w,fun x => ?_⟩
  rw [e]
  exact Iff.rfl

theorem same_local_answers :
    ∃ n : Nat, Witness filingModel (filed c) n ∧
      atInput (refs c) (capped c n) (input c) r (join (refs c) (capped c n) z (actual c n)) := by
  obtain ⟨n,w,chosen⟩ := read_amount c r z hz
  have account := (all_filings c r n w).2
  obtain ⟨rows,proof⟩ := account.2
  have all := RegistryIdentity.extract (refs c) (data _ (capped c n)) _ _ (_,rows) proof
  refine ⟨n,w,(joined _ _ _ _ (capped_valid c r n) z _).mpr ⟨hz,?_⟩⟩
  intro i on x mem wx
  obtain ⟨y,wy,fit⟩ := all (index (refs c) i) ⟨_,rfl,rfl⟩
  have eq : x = y := by
    cases i with
    | repeatPayment => exact ((payment_read c _).mp wx).trans ((payment_read c _).mp wy).symm
    | amount | net =>
      have hit : n = y := fit .amount rfl rfl .filedAmount _ rfl
      exact ((chosen x).mp mem).symm.trans hit
  subst x
  exact fit i rfl rfl

theorem compare (short : c.upper + c.concurrent < credited c) :
    ¬extendible (refs c) (plan c) (input c) r z ∧
    ∃ n : Nat, Witness filingModel (filed c) n ∧ 0 < withheld c n ∧
      atInput (refs c) (capped c n) (input c) r (join (refs c) (capped c n) z (actual c n)) := by
  obtain ⟨n,w,ok⟩ := same_local_answers c r z hz
  refine ⟨fun h => (Nat.not_le_of_lt short) ((filing c r z hz).mp h),n,w,?_,ok⟩
  have hi := ((filing_read c n).mp w).2
  unfold high at hi
  unfold withheld
  omega

end Obligations.Audit.BookAnswers
