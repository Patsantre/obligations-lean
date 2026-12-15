import Audit.BookCurrencyVariable

namespace Obligations.Audit.BookCurrency
open Consistency Composition PaymentAllocation PaymentComponents DesignatedPayment WireConsistency
open BookWires BookPayments BookReadings WireBook
open Surety (Moment)
variable {K P I B L : Type} {s : Sales K P I} [DecidableEq K] [DecidableEq B]
  (w : Book s B L)
variable (c : BookPayments.Contract) (h : Horizon)
variable (start : Moment) (rs : List Record) (r : Profile)
local notation "b₀" => principal (Accounts.debt (Book.opening w))
local notation "A" => BookReadings.assess (BookPayments.date h) r
open CurrencyClause CurrencyPayment
variable (f : Terms) (fix : Nat → Nat) (i : Side) (day : Nat)

inductive Problem where
  | issue (atDay : Nat) (cause : CurrencyClause.Issue)
  | mismatch (atDay expected actual : Nat)
  deriving DecidableEq

def test (n : Nat) : Except Problem Unit :=
  let expected := (closing w n i).principal
  match demand rs r f fix i n with
  | .error e => .error (.issue n e)
  | .ok actual => if actual = expected then .ok () else .error (.mismatch n expected actual)

def window : Nat → Except Problem Unit
  | 0 => test w rs r f fix i 0
  | n+1 => (window n).bind fun _ => test w rs r f fix i (n+1)

theorem one_day (n : Nat) :
    test w rs r f fix i n = .ok () ↔
      demand rs r f fix i n = .ok (closing w n i).principal := by
  unfold test
  cases demand rs r f fix i n with
  | error => simp
  | ok m => by_cases same : m = (closing w n i).principal <;> simp [same]

theorem window_iff (n : Nat) :
    window w rs r f fix i n = .ok () ↔
      ∀ k, k ≤ n → demand rs r f fix i k = .ok (closing w k i).principal := by
  induction n with
  | zero => simp [window,one_day]
  | succ n ih =>
    have step : window w rs r f fix i (n+1) = .ok () ↔
        window w rs r f fix i n = .ok () ∧ test w rs r f fix i (n+1) = .ok () := by
      rw [window]
      cases window w rs r f fix i n <;> simp [Except.bind]
    rw [step,one_day,ih]
    constructor
    · rintro ⟨prior,last⟩ k bound
      by_cases endDay : k = n+1
      · exact endDay.symm ▸ last
      · exact prior k (by omega)
    · intro all
      exact ⟨fun k le => all k (by omega),all _ (by omega)⟩

theorem window_exact (book : Nat → Accounts s) (l : WireBook.Ledger w book) :
    window w rs r f fix i h.cut.day = .ok () ↔
      ∀ n, n ≤ h.cut.day → ∃ z, evaluate rs r f fix i n = .ok z ∧
        Witness CurrencyConsistency.model (assessAt (s := s) r (atDay f fix n) i n z)
          (s.buyer,s.seller,⟨rate r (atDay f fix n),.ok ((book n).debt i).principal⟩) := by
  simp only [window_iff,exact_balance w _ _ l,← exact_demand]

theorem fixed_pass (compiled : compile c h start (principal w.opening.debt) (events w h) = .ok rs)
    (book : Nat → Accounts s) (l : WireBook.Ledger w book) (p : priced w r f i) :
    window w rs r f (fun _ => f.fixing) i h.cut.day = .ok () := by
  apply (window_exact w h rs r f _ i book l).mpr
  intro n le
  obtain ⟨z,run,_,v⟩ := daily_claim w c h start rs r f compiled book l i p n
  rw [Nat.min_eq_left le] at v
  refine ⟨z,?_,v⟩
  unfold evaluate
  unfold replay at run
  cases e : rate r f with
  | none => rw [e] at run; contradiction
  | some k =>
    rw [e] at run
    rw [fixed_apply _ _ _ _ _ k e]
    exact run

end Obligations.Audit.BookCurrency
