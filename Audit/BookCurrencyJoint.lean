import Audit.BookCurrencyDaily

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
variable (compiled : compile c h start (principal w.opening.debt) (events w h) = .ok rs)
variable [DecidableEq P] (episode : K) (d : Interest K P) (t : BookSanctions.Terms K P)
  (u : BookLoss.Limit K) (j : CreditorFaultConsistency.History K P)
  (a : FullDamagesConsistency.History K P)

local notation "R" => BookLoss.reviewModel u c h start b₀ (events w h) rs (key w) episode d r t j a
local notation "Q" => BookSanctions.context c h start b₀ rs (key w) episode d r t
local notation "J" => joined w c h start rs r episode d t u j a

variable (f : Side → Terms)

def priceModel : Model Unit Profile Unit (Side × Nat) (CurrencyPayment.Balance → Prop)
    (Side → Nat → CurrencyPayment.Balance) where
  admissible b := b = A ∧ ∀ i, priced w r (f i) i
  possible _ _ := True
  derives _ _ p rule := rule = fun z => replay rs r (f p.1) p.1 p.2 = .ok z ∧ z.excess = 0
  satisfies y p rule := rule (y p.1 p.2)
  gap _ p := rate r (f p.1) = none

def valued :=
  Composition.model J (priceModel w h rs r f) Projection.identity Projection.identity
    (fun _ x y => ∀ i day, Witness CurrencyConsistency.model
      (assessAt (s := s) r (f i) i day (y i day))
      (s.buyer,s.seller,⟨rate r (f i),.ok ((x.2 (min day h.cut.day)).debt i).principal⟩))

local notation "V" => valued w c h start rs r episode d t u j a f

theorem attach {x} (p : ∀ i, priced w r (f i) i) (v : Witness J A x) :
    ∃ y, Witness V A (x,y) := by
  have l := (bank_iff w c h r d _).mp ((Composition.witness_iff ..).mp v).2.1
  have perSide (i : Side) := Classical.axiomOfChoice
    (daily_claim w c h start rs r (f i) compiled x.2 l i (p i))
  obtain ⟨y,ey⟩ := Classical.axiomOfChoice perSide
  refine ⟨y,(Composition.witness_iff ..).mpr ⟨v,⟨trivial,?_⟩,fun i day => (ey i day).2.2⟩⟩
  rintro _ ⟨i,day⟩ _ rfl
  exact ⟨(ey i day).1,(ey i day).2.1⟩

theorem joint : JointlyRealizable V := by
  intro b ok
  have e : b = A := ok.2.1
  subst b
  obtain ⟨x,v⟩ := BookWires.joint w c h start rs r compiled episode d t u j a _ ok.1
  obtain ⟨y,e⟩ := attach w c h start rs r compiled episode d t u j a f ok.2.2 v
  exact ⟨_,e⟩

theorem unique {x x' y y'} (v : Witness V A (x,y)) (v' : Witness V A (x',y')) : y = y' := by
  funext i day
  have e := ((Composition.witness_iff ..).mp v).2.1.2 () (i,day) _ rfl
  have e' := ((Composition.witness_iff ..).mp v').2.1.2 () (i,day) _ rfl
  exact Except.ok.inj (e.1.symm.trans e'.1)

end Obligations.Audit.BookCurrency
