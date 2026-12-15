import Audit.BookAnnexDates
namespace Obligations.Audit.BookAnnex
open IndependentGuarantee IndependentGuarantee.BeneficiaryLiability IndependentGuarantee.Variation
open BookBankGap (actual)
open BookBeneficiary (Point)
open BookUnified (burden ledger105)
open BookExpenseLink (recourse evidence split allocated amounts)
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

open BookAuthorArchive BookCoercion BookFill.ChargeTests
open BookExpenseLink (history accepted)
variable (mode : Reading) (date : Bool) (d : Int) (court : Nat)
    (q : Journal → Nat → Prop) (xs : List Point) (g : Ground)
    (x y : Nat) (a b : Cause) (u v : Nat)

def together := atDate mode date d court q g x y a b u v ∧ history xs d

theorem exact105 :
    together mode date d court q xs g x y a b u v ↔
    BookUnified.accept xs d = true ∧ court = fee mode ∧
    demands (record date) endDate (atDay date) (cap date) q ∧
    ∃ i j, cost g x a = some i ∧ cost g y b = some j ∧
      u = d.toNat + i ∧ v = burden d + j := by
  rw [together,atDate_iff,dated_iff,accepted]
  constructor
  · rintro ⟨⟨⟨bound,f,req⟩,ok⟩,curve⟩
    exact ⟨⟨bound,curve⟩,f,req,(balance_iff g d bound ..).mp ok⟩
  rintro ⟨⟨bound,curve⟩,f,req,net⟩
  exact ⟨⟨⟨bound,f,req⟩,(balance_iff g d bound ..).mpr net⟩,curve⟩

def check (qs : Queries) :=
  BookUnified.accept xs d && (decide (court = fee mode) &&
    (BookEffective.check (table date qs) &&
     decide (((cost g x a).map (d.toNat + ·), (cost g y b).map (burden d + ·)) =
       (some u,some v))))

theorem check_exact (qs : Queries) :
    check mode date d court xs g x y a b u v qs = true ↔
    together mode date d court (asks qs) xs g x y a b u v := by
  simp only [check,Bool.and_eq_true,decide_eq_true_iff,table_exact,exact105]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_))
  cases cost g x a <;> cases cost g y b <;> simp [eq_comm]

end Obligations.Audit.BookAnnex
