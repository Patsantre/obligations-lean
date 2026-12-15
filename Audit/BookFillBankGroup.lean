import Audit.BookFillBank
namespace Obligations.Audit.BookFill
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings
open BookChronology hiding Field
open BookSuretyPayment
open BookBankGap (Field)
variable {Id Party X : Type} {V : X → Type}
variable (terms : Terms) (xs : Lawsuits Id Party) (r : Profile)
variable (bank : BookBankGap.Case) (gap : Option Int)
variable (o : Full (bankFields Id Party V)) (s : Supply Id Party (bankFields Id Party V) afterBank)
local notation "I" => bankItem (Id := Id) (Party := Party) bank gap V

noncomputable def withBank : Supply Id Party (bankFields Id Party V) afterTitle :=
  insertGroup bankRoot I s

theorem bank_group_fit :
    (∀ i, fits (I i) terms xs r o) ↔ BookBankGap.possible bank gap r (bankAt o) := by
  rw [BookBankGap.range_exact]
  constructor
  · intro test
    obtain ⟨y,a,hy⟩ := test false
    obtain ⟨v,b,hv⟩ := test true
    change IndependentGuarantee.BeneficiaryLiability.Shares at y
    change Nat × Nat at v
    have left := (bank_line o (BookBankGap.allocation y)).mp hy
    have right := (bank_line o (BookBankGap.liability gap v)).mp hv
    have val : bankAt o .bank = y.bank := left .bank _ rfl
    refine ⟨y,v,⟨a.1,b.1,?_⟩,?_⟩
    · intro delta eq
      have pay : bankAt o .bank = delta + v.2 := right .bank _ (by simp [BookBankGap.liability,eq])
      omega
    funext k
    cases k
    · exact val
    · exact left .principal _ rfl
    · exact left .surety _ rfl
    · exact right .gross _ rfl
    exact right .balance _ rfl
  rintro ⟨y,v,⟨a,b,eq⟩,val⟩ i
  cases i
  · refine ⟨y,GuaranteeLossConsistency.loss_witness _ bank.admissible _ a,
      (bank_line o (BookBankGap.allocation y)).mpr ?_⟩
    rw [val]
    rintro (_|_|_|_|_) z h <;> first | exact Option.some.inj h | cases h
  refine ⟨v,(BookBankGap.charge_witness bank v).mpr b,
    (bank_line o (BookBankGap.liability gap v)).mpr ?_⟩
  rw [val]
  rintro (_|_|_|_|_) z h
  · cases t : gap with
    | none => simp [BookBankGap.liability,t] at h
    | some delta =>
      have yes := eq delta t
      simp [BookBankGap.liability,t] at h
      simp [BookBankGap.sheet]
      omega
  all_goals first | exact Option.some.inj h | cases h

theorem bank_all_ready :
    allReady terms xs r (withBank bank gap s) ↔ allReady terms xs r s :=
  (group_iff bankRoot I s bankDistinct bankNeed bankPrimary (fun _ i => ready i terms xs r)).trans
    (and_iff_right (bank_ready terms xs r bank gap))

theorem bank_all_fit :
    allFit terms xs r (withBank bank gap s) o ↔
      BookBankGap.possible bank gap r (bankAt o) ∧ allFit terms xs r s o :=
  (group_iff bankRoot I s bankDistinct bankNeed bankPrimary (fun _ i => fits i terms xs r o)).trans
    (and_congr (bank_group_fit terms xs r bank gap o) Iff.rfl)

def bankTail (y : Field → Int) (tail : (i : X) → V i) : (j : Field ⊕ X) → bankType V j
  | .inl i => y i
  | .inr i => tail i

end Obligations.Audit.BookFill
