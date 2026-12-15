import Audit.BookFillTitleLaw
namespace Obligations.Audit.BookFill
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party X : Type} {V : X → Type}
variable [DecidableEq Id] [DecidableEq Party]
  (p : ConsecutivePayments Id Party) (q : BookSanctions.Case Id Party)
  (terms : Terms) (xs : Lawsuits Id Party)

variable (b : Nat) (d : Surety.Distribution)
variable (m : Resale Id Party) (onDay : Nat) (cut : Moment) (r : Profile)
open ClaimTransfer hiding Terms
variable (g : DealFacts Id Party) (acct : Collection Id Party d)

inductive TitleKey where | ban | time | form | money | risk
  deriving DecidableEq

def titleRoot : TitleKey → Paragraph
  | .ban => ⟨.succession,6⟩
  | .time => ⟨.succession,7⟩
  | .form => ⟨.succession,8⟩
  | .money => ⟨.succession,9⟩
  | .risk => ⟨.succession,10⟩

def TitleValue (Id Party : Type) : TitleKey → Type
  | .ban => Bool
  | .time => Future.Stage
  | .form => Except Formality.Problem Formality.Effect
  | .money => Except Bargain.Problem Bargain.Turnover
  | .risk => Except Priority.Problem (Option (Priority.Risk Id Party))

def titleLedger : (k : TitleKey) → TitleValue Id Party k
  | .ban => breach p d m cut g
  | .time => stageValue p d m onDay cut g
  | .form => effectValue p d m cut g
  | .money => turnoverValue p d m cut g acct
  | .risk => riskValue p d m cut g

def titleType (Id Party : Type) (V : X → Type) : TitleKey ⊕ X → Type
  | .inl k => TitleValue Id Party k
  | .inr k => V k

abbrev titleFields (Id Party : Type) (V : X → Type) := ivFields Id Party (titleType Id Party V)

def titleLine (V : X → Type) (k : TitleKey) (v : TitleValue Id Party k)
    (state : Option (ClaimTransferConsistency.Result Party)) :
    saleReport Id Party (successorValue Id Party (titleType Id Party V))
  | .inr (some (.inr (some (some (some (some (.inl .assignment))))))) => state
  | .inr (some (.inr (some (some (some (some (.inr (.inl j)))))))) =>
    if h : k = j then some (h ▸ v) else none
  | _ => none

def titleItem (V : X → Type) : (k : TitleKey) → Item Id Party (titleFields Id Party V) (titleRoot k)
  | .ban => ⟨m.effective,cut,PUnit.unit,fun _ => (admissionAt p d m cut g).history,fun v =>
      titleLine V .ban v.2 (some {assignedValue d m with holderLeft := v.1.2.2.1})⟩
  | .time => ⟨m.effective,cut,⟨Id,Party,Unit,inferInstance,inferInstance,inferInstance,PUnit.unit⟩,
      fun _ => (stageAt p d m onDay cut g).history,fun v => titleLine V .time v none⟩
  | .form => ⟨g.third.acquired,cut,⟨Id,Party,Unit,inferInstance,inferInstance,inferInstance,PUnit.unit⟩,
      fun _ => (registryAt p d m cut g).history,fun v => titleLine V .form (.ok v.2) (atMove v.1)⟩
  | .money => ⟨g.received,cut,⟨Id,Party,inferInstance,inferInstance,Unit,Unit,d.remaining.surety,inferInstance,PUnit.unit⟩,
      fun _ => (turnoverAt p d m cut g acct).history,fun v =>
      titleLine V .money (.ok v.2.2) (some {assignedValue d m with holder := v.2.1})⟩
  | .risk => ⟨g.paidOn,cut,⟨Id,Party,inferInstance,inferInstance,Unit,PUnit.unit⟩,
      fun _ => (riskAt p d m cut g).history,fun v => titleLine V .risk (.ok (some v))
        (some {assignedValue d m with holder := v.earlier.recipient,holderLeft := v.earlier.units})⟩

theorem title_ready (ok : TitleOK p d m cut g acct) (k : TitleKey) :
    ready (titleItem p d m onDay cut g acct V k) terms xs r := by
  obtain ⟨time,money⟩ := title_valid p d m onDay cut g acct ok
  cases k
  · refine ⟨trivial,?_⟩
    intro x y _ _ eq; change x = y at eq; rw [eq]
  · refine ⟨time,?_⟩
    intro x y _ _ eq; change x = y at eq; rw [eq]
  · refine ⟨ok.registration,?_⟩
    intro x y _ _ eq; change x = y at eq; rw [eq]
  · refine ⟨money,?_⟩
    intro x y _ _ eq; change x = y at eq; rw [eq]
  refine ⟨ok.risk,?_⟩
  intro x y _ _ eq; change x = y at eq; rw [eq]

end Obligations.Audit.BookFill
