import Audit.BookExpenseLinkDates
namespace Obligations.Audit.BookExpenseLink
open IndependentGuarantee IndependentGuarantee.BeneficiaryLiability IndependentGuarantee.Variation
open BookCashBankTests (L over award2 check2)
open BookBankGap (actual)
open BookBeneficiary (Point assigned)
open BookUnified (burden contribution ledger105)
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000
open BookAuthorArchive BookCoercion BookFill.ChargeTests

def history (xs : List Point) (d : Int) :=
  BookBridge.funded .full [] (BookUnified.dossier xs d) contribution 0 ∧
  (∀ r ∈ xs, r.reimbursed ≤ contribution) ∧
  ∃ f, BookBeneficiary.consistent 450 50 xs f ∧ f contribution = burden d

theorem accepted (xs : List Point) (d : Int) :
    BookUnified.accept xs d = true ↔ (0 ≤ d ∧ d ≤ 30) ∧ history xs d := by
  rw [BookUnified.decision .author true true true true .deathFirst]
  constructor
  · rintro ⟨a,_,h⟩
    exact ⟨(BookCoercion.verified_exact ..).mp a,h⟩
  rintro ⟨h,t⟩
  exact ⟨(BookCoercion.verified_exact ..).mpr h,BookUnified.shares105 _ h.1 h.2,t⟩

def together (mode : Reading) (date : Bool) (d : Int) (court : Nat)
    (q : Journal → Nat → Prop) (xs : List Point) (x : Nat) (c : Causation) (b p : Nat) :=
  atDate mode date d court q x c b p ∧ history xs d

theorem exact105 (mode : Reading) (date : Bool) (d : Int) (court : Nat)
    (q : Journal → Nat → Prop) (xs : List Point) (x : Nat) (c : Causation) (b p : Nat) :
    together mode date d court q xs x c b p ↔
    BookUnified.accept xs d = true ∧ court = fee mode ∧
    demands (record date) endDate (atDay date) (cap date) q ∧
    b = d.toNat ∧ ∃ e, extra x c = some e ∧ p = burden d + e := by
  rw [together,atDate_iff,dated_iff,accepted]
  constructor
  · rintro ⟨⟨⟨bound,f,req⟩,ok⟩,curve⟩
    exact ⟨⟨bound,curve⟩,f,req,(cost_iff _ bound ..).mp ok⟩
  rintro ⟨⟨bound,curve⟩,f,req,net⟩
  exact ⟨⟨⟨bound,f,req⟩,(cost_iff _ bound ..).mpr net⟩,curve⟩

def check (mode : Reading) (date : Bool) (d : Int) (court : Nat)
    (qs : Queries) (xs : List Point) (x : Nat) (c : Causation) (b p : Nat) :=
  BookUnified.accept xs d && (decide (court = fee mode) &&
    (BookEffective.check (table date qs) && (decide (b = d.toNat) &&
     decide ((extra x c).map (burden d + ·) = some p))))

theorem check_exact (mode : Reading) (date : Bool) (d : Int) (court : Nat)
    (qs : Queries) (xs : List Point) (x : Nat) (c : Causation) (b p : Nat) :
    check mode date d court qs xs x c b p = true ↔
      together mode date d court (asks qs) xs x c b p := by
  simp only [check,Bool.and_eq_true,decide_eq_true_iff,table_exact,exact105]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_)))
  cases extra x c
  · simp
  simp
  exact eq_comm

end Obligations.Audit.BookExpenseLink
