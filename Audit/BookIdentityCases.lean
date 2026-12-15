import Audit.BookPortfolioGap
namespace Obligations.Audit.BookFill
open Consistency Composition BookReadings BookChronology BookSuretyPayment
open Surety (ConsecutivePayments PostedPayments Moment)
namespace Identity
variable {Id Party I : Type} [DecidableEq Id] [DecidableEq Party] {r : Profile}

structure Case (Id Party : Type) [DecidableEq Id] [DecidableEq Party] (r : Profile) where
  X : Type
  V : X → Type
  p : ConsecutivePayments Id Party
  out : PostedPayments Id Party
  a : Nat
  b : Nat
  other : Nat
  cut : Moment
  day : Nat
  amount : Nat
  terms : Terms
  rows : Supply Id Party V missing
  debt : out.file.loan.id = p.opening.loan.id
  undertaking : out.file.terms.id = p.opening.terms.id
  before : due p p.opening = .ok a
  after : due p (first p) = .ok b
  ord : b ≤ a
  now : out.file.collectiblePrincipal day p.demand none p.imputation = .ok amount
  fixed : staticRows rows
  good : works (refsAt (location p cut day (rest terms rows)))
    (BookColumns.plan (refsAt (location p cut day (rest terms rows)))
      (whole p out a b other cut day amount (rest terms rows))) (histories cut day) r

def planOf (d : Case Id Party r) : SectionPlan (Lawsuits Id Party) r :=
  sectionPlan d.p d.out d.a d.b d.other d.cut d.day d.amount d.terms r d.rows d.ord d.fixed d.good

variable (d e : Case Id Party r)
def sameDebt :=
  d.p.opening.loan.id = e.p.opening.loan.id ∧ d.p.opening.terms.id = e.p.opening.terms.id

def samePayment := sameDebt d e ∧ d.p.suretyPayment.day = e.p.suretyPayment.day

def sameSnapshot := sameDebt d e ∧ d.cut = e.cut ∧ d.day = e.day

variable (cases : I → Case Id Party r)
def links (x z : Portfolio.Address I) :=
  x.2 = z.2 ∧ match x.2 with
    | .surviving => sameSnapshot (cases x.1) (cases z.1)
    | .untouched => x.1 = z.1
    | _ => samePayment (cases x.1) (cases z.1)

def consistentFacts (h : I → Lawsuits Id Party) :=
  (∀ i j, samePayment (cases i) (cases j) → (cases i).p = (cases j).p) ∧
  (∀ i j, sameSnapshot (cases i) (cases j) →
    (cases i).out.file = (cases j).out.file ∧ (cases i).p.demand = (cases j).p.demand ∧
    (cases i).p.imputation = (cases j).p.imputation ∧ h i = h j)

end Identity
end Obligations.Audit.BookFill
