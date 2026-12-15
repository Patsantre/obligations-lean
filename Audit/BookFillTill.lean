import Audit.BookFillExchangeJoint
import Audit.BookCashEarly
namespace Obligations.Audit.BookFill
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings
open Surety (Moment)
open PaymentAllocation RecipientPayment BookRevaluation
variable {P B : Type} [DecidableEq P] [DecidableEq B]

structure Till (P B : Type) where
  goods : Type
  office : Type
  standard : Type
  source : Type
  sales : Sales String P goods
  file : Dossier sales B office
  cash : BookCash.Cash sales standard source
  before : BookRevaluation.Position
  after : BookRevaluation.Position
  days : Series
  refusal : BookCash.Refusal
  transfer : WireBook.Entry String B office

inductive TillKey where | proper | fee | recipient | payer | early | wire | currency | use | loss | cap | conduct
  deriving DecidableEq

def tillRoot : TillKey → Paragraph
  | .proper => ⟨.performance,0⟩
  | .fee => ⟨.performance,2⟩
  | .recipient => ⟨.performance,5⟩
  | .payer => ⟨.performance,6⟩
  | .early => ⟨.performance,8⟩
  | .wire => ⟨.performance,9⟩
  | .currency => ⟨.performance,10⟩
  | .use => ⟨.performance,11⟩
  | .loss => ⟨.liability,0⟩
  | .cap => ⟨.liability,8⟩
  | .conduct => ⟨.liability,12⟩


variable (d : Till P B) (t : BookReadings.Terms) (r : Profile)
local notation "G" => d.file
local notation "C" => d.cash
local notation "A" => d.before
local notation "Z" => d.after
local notation "H" => d.file.horizon
local notation "W" => d.file.wires
local notation "X" => d.file.first
local notation "F" => d.file.fx
local notation "R" => d.file.profile
local notation "M" => BookCash.assessment G C A
local notation "D" => docket G d.days
local notation "O" => opening W F
local notation "V" => assess W R O d.transfer d.file.first.day

structure TillOK : Prop where
  profile : r = R
  accepted : BookCash.inputs G C A Z d.days
  early : BookCash.isolated G C d.days d.refusal
  first : d.transfer ∈ d.file.wires.rows
  date : WireConsistency.legalDay d.transfer.wire (BookWires.reading R) = some (some d.file.first.day)
  row : BookRevaluation.row d.transfer d.file.first.day = X

def tillBlock : Block TillKey where
  root := tillRoot
  distinct := by intro i j h; cases i <;> cases j <;> first | rfl | cases h
  need := by intro i; apply (bankRemaining_exact _).mp; cases i <;> rfl
  primary := by intro i; have h := leader_root (tillRoot i); cases i <;> exact h
  unrestricted := by intro i; cases i <;> rfl
  args
    | .proper => ⟨d.standard,d.source,AmountOnDay,PUnit.unit⟩
    | .fee | .early => PUnit.unit
    | .recipient | .payer => ⟨String,P,d.goods,frame d.sales A,BookCash.target C A,inferInstance,inferInstance,PUnit.unit⟩
    | .wire => ⟨String,P,d.goods,B,d.office,frame d.sales O,inferInstance,inferInstance,PUnit.unit⟩
    | .currency => ⟨P,d.goods,PUnit.unit⟩
    | .use => ⟨String,P,d.goods,d.sales,inferInstance,PUnit.unit⟩
    | .loss => ⟨String,P,inferInstance,inferInstance,String × Nat,PUnit.unit⟩
    | .cap | .conduct => ⟨String,P,inferInstance,inferInstance,PUnit.unit⟩

def tillDate : TillKey → Moment
  | .proper | .recipient | .payer => (M).cut
  | .wire | .fee | .currency | .use => ⟨d.file.first.day,0⟩
  | _ => d.file.horizon.cut

def tillSource : (tillBlock d).Source where
  cut := tillDate d
  known
    | .use | .early | .loss | .conduct | .cap => d.file.horizon.known
    | i => tillDate d i
  facts
    | .proper => ThirdPartyClaims.assess (M).history
    | .recipient => ThirdPartyReceipt.recipient (M).history.toFile
    | .payer => (M).history.toFile.toHistory
    | .early => BookCash.offer G d.refusal
    | .wire => (V).history
    | .fee => (WireTransferParagraphs.paymentCase V d.transfer.fee d.file.first.day).history.toHistory
    | .currency => (BookCurrency.assessAt (s := d.sales) R
        (BookRevaluation.terms (d.file.fx d.file.first.side) d.file.first.day)
        d.file.first.side d.file.first.day ((O).units d.file.first.side)).history
    | .use => (BookUse.input H d.file.previous d.file.useTerms X).history
    | .loss => d.file.original
    | .cap => (BookLoss.assessment D d.file.limit).history
    | .conduct => d.file.conduct

end Obligations.Audit.BookFill
