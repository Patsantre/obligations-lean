import Audit.BookWireBalance

namespace Obligations.Audit.BookWires
open Consistency Composition PaymentAllocation PaymentComponents DesignatedPayment WireConsistency
open BookPayments BookReadings WireBook
open Surety (Moment)
variable {K P I B L : Type} {s : Sales K P I} [DecidableEq K] [DecidableEq B]
  (w : Book s B L)
variable (c : BookPayments.Contract) (h : Horizon)
variable (start : Moment) (rs : List Record) (r : Profile)
local notation "b₀" => principal (Accounts.debt (Book.opening w))
local notation "A" => BookReadings.assess (BookPayments.date h) r
variable (compiled : compile c h start (principal w.opening.debt) (events w h) = .ok rs)
variable [DecidableEq P] (episode : K) (d : Interest K P) (t : BookSanctions.Terms K P)
  (u : BookLoss.Limit K) (j : CreditorFaultConsistency.History K P)
  (a : FullDamagesConsistency.History K P)

local notation "R" => BookLoss.reviewModel u c h start b₀ (events w h) rs (key w) episode d r t j a
local notation "Q" => BookSanctions.context c h start b₀ rs (key w) episode d r t

def once : List K → Bool
  | [] => true
  | x::xs => !xs.contains x && once xs

def inScope :=
  aligned w c r ∧ route w h = some (events w h) ∧ w.ruble = d.currency ∧
  (w.opening.debt d.side).delayInterest = 0 ∧
  once (w.rows.map Entry.id) = true ∧
  ∀ x ∈ w.rows, d.file.receipts.any (fun receipt => receipt.id == x.id) = false

def bankModel : Model Unit Profile Unit Nat (Accounts s → Prop) (Nat → Accounts s) where
  admissible b := b = A ∧ inScope w c h r d
  possible _ _ := True
  derives _ _ day f := f = Trace w day w.opening w.rows
  satisfies book n f := f (book n)
  gap _ _ := False

theorem bank_iff (book : Nat → Accounts s) :
    Witness (bankModel w c h r d) A book ↔ WireBook.Ledger w book := by
  constructor
  · intro v n
    exact v.2 () n _ rfl
  · intro l
    refine ⟨trivial,?_⟩
    rintro _ k f e
    rw [e]
    exact l k

def joined :=
  Composition.model R (bankModel w c h r d) Projection.identity Projection.identity
    (fun _ x book =>
      agrees w h rs book x.1.1.1.1.1.1.1 ∧ ∀ day,
        (BookSanctions.account Q).incident.breachOn (day+1) = bankBase h start book d.side day ∧
        (BookSanctions.tariff Q).incident.breachOn (day+1) = bankBase h start book d.side day)

local notation "J" => joined w c h start rs r episode d t u j a

theorem extract {x} (v : Witness R A x) :
    Witness (review rs r) A x.1.1.1.1.1.1 := by
  refine ⟨v.1.1.1.1.1.1.1,?_⟩
  intro n k f e
  exact v.2 (.inl (.inl (.inl (.inl (.inl (.inl n))))))
    (.inl (.inl (.inl (.inl (.inl (.inl k))))))
    (.inl (.inl (.inl (.inl (.inl (.inl f)))))) e

theorem combine (link : aligned w c r) {x book} (v : Witness R A x)
    (l : WireBook.Ledger w book) : Witness J A (x,book) := by
  have bal := same w c h start rs r compiled (extract w c h start rs r episode d t u j a v) book l
  apply (Composition.witness_iff ..).mpr
  refine ⟨v,(bank_iff w c h r d book).mpr l,bal,?_⟩
  intro day
  have eq := base_eq w c h start rs r link bal d.side day
  exact ⟨(v.1.1.1.1.1.1.2.2.1 day).1.trans eq,(v.1.1.1.1.1.2.2.2 day).trans eq⟩

theorem joint : JointlyRealizable J := by
  intro b ok
  have e : b = A := ok.2.1
  subst b
  have scope : inScope w c h r d := ok.2.2
  obtain ⟨x,v⟩ := BookLoss.joint u c h start b₀ (events w h) rs compiled (key w) episode
    (different w) d r t j a _ ok.1
  obtain ⟨book,l⟩ := (ledger_iff w).mpr ((route_iff w h).mp scope.2.1)
  exact ⟨_,combine w c h start rs r compiled episode d t u j a scope.1 v l⟩

end Obligations.Audit.BookWires
