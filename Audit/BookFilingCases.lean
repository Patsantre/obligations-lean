import Audit.BookFilingTests
import Audit.BookFilingLimit
namespace Obligations.Audit.BookFiling
open Consistency Composition Paragraphs RegistryIdentity BookReadings SuretyConsistency
open Surety (Moment PaymentSplit splitPayment)

variable (c : Case) (r : Profile)

theorem capped_valid (n : Nat) : validAt (refs c) (capped c n) (input c) r := by
  intro i _
  constructor
  · cases i
    · exact c.ordered
    · exact c.bounds
    · exact c.bounds
  · intro x y _ _ eq
    cases i <;> change x = y at eq <;> rw [eq]

theorem all_filings (n : Nat) (w : Witness filingModel (filed c) n) :
    works (refs c) (capped c n) (fun b => b = input c) r ∧
    accounts c n r (actual c n) := by
  obtain ⟨le,hi⟩ := (filing_read ..).mp w
  have account := (accounts_exact c n r _).mpr ⟨le,hi,rfl⟩
  refine ⟨?_,account⟩
  rw [BookPins.works_exact _ _ _ _ (fun _ => 0)]
  rintro b rfl
  refine ⟨capped_valid c r n,?_⟩
  obtain ⟨x,hit⟩ := account.2
  exact (BookPins.certificate_iff _ _ _ (fun _ => True) (fun _ => 0) (capped_valid c r n)).mpr
    ⟨(_,x),hit⟩

theorem no_loss_of_options (n : Nat) :
    (∃ o, accounts c n r o) ↔ Witness filingModel (filed c) n := by
  constructor
  · rintro ⟨o,w⟩
    obtain ⟨x,y,_⟩ := (accounts_exact ..).mp w
    exact (filing_read ..).mpr ⟨x,y⟩
  · exact fun w => ⟨_,(all_filings c r n w).2⟩

theorem old_iff (n : Nat) (o : Field → Nat) (w : accounts c n r o) :
    possible c r o ↔ withheld c n = 0 := by
  constructor
  · intro h
    obtain ⟨m,_,eq⟩ := extract c r o h
    have same : m = n := (congrFun eq .filedAmount).symm.trans w.1
    rw [same] at eq
    exact (conservation c n r o w).2.2.2.mp eq
  · intro zero
    obtain ⟨lo,hi,_⟩ := (accounts_exact ..).mp w
    have ok : credited c ≤ n := Nat.le_of_sub_eq_zero zero
    exact (range_exact ..).mpr ⟨n,⟨Nat.max_le.mpr ⟨lo,ok⟩,hi⟩,(conservation c n r o w).2.2.2.mpr zero⟩

example : accounts (sample 6) 5 sarbash (actual (sample 6) 5) ∧
    actual (sample 6) 5 .credit = 5 ∧ actual (sample 6) 5 .excess = 1 ∧
    (split (sample 6)).repeated = 0 ∧ withheld (sample 6) 5 = 1 :=
  ⟨(accounts_exact ..).mpr ⟨by decide,by decide,rfl⟩,rfl,rfl,rfl,rfl⟩

example : accounts (sample 12) 4 sarbash (actual (sample 12) 4) ∧
    actual (sample 12) 4 .credit = 4 ∧ actual (sample 12) 4 .excess = 8 ∧
    (split (sample 12)).repeated = 3 ∧ withheld (sample 12) 4 = 4 :=
  ⟨(accounts_exact ..).mpr ⟨by decide,by decide,rfl⟩,rfl,rfl,rfl,rfl⟩

end Obligations.Audit.BookFiling
