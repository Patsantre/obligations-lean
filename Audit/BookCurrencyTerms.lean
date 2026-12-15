import Audit.BookCurrencyCredit
import Audit.BookWireDetails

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
open CurrencyClause CurrencyPayment


structure Terms where
  nominal : Nat
  unit : DebtUnit
  source : Source
  fixing : Nat
  rounding : Rounding
  evidence : Evidence

def exchange (r : Profile) : CurrencyConsistency.Reading :=
  if r.exchange54 then .plenum54 else .sarbash

theorem selected (r : Profile) (t : BookReadings.Terms) :
    choose r t (axis ⟨.performance,10⟩) = exchange r := rfl

variable (f : Terms)
def valuation : Valuation := ⟨f.source,fun _ => f.fixing,f.rounding⟩
def rate := CurrencyConsistency.applicable (exchange r) (valuation f) f.evidence f.unit 0
def initial : Balance := ⟨.whole f.nominal,0⟩

def assessAt (i : Side) (day : Nat) (z : Balance) :
    Assessment (CurrencyConsistency.History P I) CurrencyConsistency.Reading :=
  ⟨⟨s.seller,s.buyer,(s.contract i).item,f.nominal,f.unit,valuation f,f.evidence,z⟩,
    ⟨day,0⟩,⟨day,0⟩,exchange r⟩

def quote (z : Balance) : Except CurrencyClause.Issue Nat :=
  match rate r f with
  | none => .error .rateEvidenceMissing
  | some k => z.outstanding.quote k f.rounding

theorem registered :
    Paragraphs.Specializes (CurrencyConsistency.model (P := P) (I := I))
      (Paragraphs.entry ⟨.performance,10⟩).statement := by
  repeat first | exact .direct | apply Paragraphs.Specializes.typeArg | apply Paragraphs.Specializes.arg

theorem exact_result (i : Side) (day : Nat) (z : Balance) (out : P × P × CurrencyConsistency.Outcome) :
    Witness CurrencyConsistency.model (assessAt (s := s) r f i day z) out ↔
      out = (s.buyer,s.seller,⟨rate r f,if z.outstanding.numerator = 0 then .ok 0 else quote r f z⟩) := by
  let a := assessAt (s := s) r f i day z
  have unique (y) (v : Witness CurrencyConsistency.model a y) :
      y = (s.buyer,s.seller,⟨rate r f,if z.outstanding.numerator = 0 then .ok 0 else quote r f z⟩) := by
    obtain ⟨b,p,k,t⟩ := y
    obtain ⟨b₁,p₁,k₁,t₁⟩ := v.1
    change b = s.buyer at b₁
    change p = s.seller at p₁
    change k = rate r f at k₁
    change t = CurrencyConsistency.rublesDue a.history k at t₁
    subst b p t k
    rfl
  refine ⟨unique _,?_⟩
  rintro rfl
  obtain ⟨y,v⟩ := registered.realizable (Paragraphs.entry ⟨.performance,10⟩).proved a
    (by change (Moment.mk day 0).before ⟨day,0⟩ = false; simp [Moment.before])
  exact (unique y v) ▸ v

theorem gap (i : Side) (day : Nat) (z : Balance) :
    CurrencyConsistency.model.gap (assessAt (s := s) r f i day z) () ↔ rate r f = none :=
  Iff.rfl

end Obligations.Audit.BookCurrency
