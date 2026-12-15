import Audit.BookUse

namespace Obligations.Audit.BookUse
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
variable (f : Side → BookCurrency.Terms) (previous : Accounts s)
  (terms : WireTransferParagraphs.UseTerms) (x : Row)
local notation "V" => BookCurrency.valued w c h start rs r episode d t u j a f

def matchFirst (report : Except InterestForUse.Issue UseInterestConsistency.Balances) :=
  ∃ b, report = .ok b ∧ b.original = w.opening.debt x.side ∧
    b.otherDebt = w.opening.debt (other x.side) ∧
    b.remaining = update w w.opening.debt x x.side ∧
    (events w h).head? = some ⟨⟨x.day,0⟩,b.original.principal-b.remaining.principal,.atPayment x.side⟩

def periodModel : Model Unit Profile Unit Unit UseInterestConsistency.Finding
    (Except InterestForUse.Issue UseInterestConsistency.Balances) where
  admissible b := b = A ∧ ready w h previous terms x
  possible _ := UseInterestConsistency.period.possible (input h previous terms x)
  derives _ := UseInterestConsistency.period.derives (input h previous terms x)
  satisfies := (UseInterestConsistency.period (s := s)).satisfies
  gap _ := UseInterestConsistency.period.gap (input h previous terms x)

def combined :=
  Composition.model V (periodModel w h r previous terms x) Projection.identity Projection.identity
    (fun _ y report => matchFirst w h x report ∧
      ∀ day, ∃ z, BookCurrency.replay rs r (f x.side) x.side day = .ok z ∧
        z = y.2 x.side day ∧
        Witness CurrencyConsistency.model
          (BookCurrency.assessAt (s := s) r (f x.side) x.side day z)
          (s.buyer,s.seller,⟨BookCurrency.rate r (f x.side),
            .ok ((y.1.2 (min day h.cut.day)).debt x.side).principal⟩))

local notation "U" => combined w c h start rs r episode d t u j a f previous terms x

theorem attach (p : ready w h previous terms x) {y} (v : Witness V A y) :
    Witness U A (y,.ok (result w x)) := by
  obtain ⟨_,_,e⟩ := first w h previous terms x p
  have details := (Composition.witness_iff ..).mp v
  apply (Composition.witness_iff ..).mpr
  refine ⟨v,witness w h previous terms x p,⟨_,rfl,rfl,rfl,?_,?_⟩,?_⟩
  · simp [result,update]
  · rw [e]
    simp [result,transfer,paymentPart,update]
  · intro day
    exact ⟨_,(details.2.1.2 () (x.side,day) _ rfl).1,rfl,details.2.2 x.side day⟩

theorem joint : JointlyRealizable U := by
  intro b ok
  have e : b = A := ok.2.1
  subst b
  obtain ⟨y,v⟩ := BookCurrency.joint w c h start rs r compiled episode d t u j a f _ ok.1
  exact ⟨_,attach w c h start rs r episode d t u j a f previous terms x ok.2.2 v⟩

theorem exact_extensions (ok : (U).admissible A) {y} :
    (∃ z out, Witness U A ((y,z),out)) ↔ Witness J A y := by
  constructor
  · rintro ⟨z,out,v⟩
    exact ((Composition.witness_iff ..).mp ((Composition.witness_iff ..).mp v).1).1
  · intro v
    obtain ⟨z,e⟩ := BookCurrency.attach w c h start rs r compiled episode d t u j a f ok.1.2.2 v
    exact ⟨z,_,attach w c h start rs r episode d t u j a f previous terms x ok.2.2 e⟩

end Obligations.Audit.BookUse
