import Audit.BookPromiseCutsRaw
namespace Obligations.Audit.BookPromiseCuts
open IndependentGuarantee BookPromise
open BookWarningCuts
open BookSubrogCuts
open BookSuretyCuts
open BookPenaltyCuts
open BookAccessoryCuts Penalty
open Security BookExchangeCuts
open ReciprocalPerformance BookSynallagma
open PerformanceTerm ConditionalPerformance UnilateralExercise
open BookLodgeTrace BookLodging Deposit BookCreditorCuts
open SolidaryCreditors BookPriorityClaim
open PluralObligation BookMatrix
open BookNamedBond (Scenario)
open BookPrioritySheet BookChoiceGroups BookRemedies BookFill
open PersonalLiquidationConsistency (Sequence)
open PartialPerformanceConsistency
open BookFill.ChargeTests BookSuretyPayment ParagraphSources Paragraphs
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
set_option quotPrecheck false
variable (part objected intact yes : Bool) (seq : Sequence) (delta : Int)
variable (f : BookRemedies.File) (g : Option Pick) (a : Account) (m : Menu)
variable (mail : BookChoiceGroups.Mail) (gs : Grants)
variable {n : Nat} (x : BookSharedMatrix.Entry 1 n) (xs : List (BookSharedMatrix.Entry 1 n))
variable (detail : Bool) (prices : BookCostRegister.Prices) (limit : BookActRegister.Horizon)
variable (i : Option Nat) (day : Nat) (r : Vector 1) (t : SolidaryCreditors.Terms n)
variable (pool : List (SolidaryCreditors.Demand n)) (primary priority : BookCreditorCuts.Log n)
variable (j : Fin n) (file : BookLodgeTrace.File)

variable {P A : Type} {contract : UnilateralExercise.Agreement P A}
variable (extra : List Trigger) (os : BookTriggerCuts.Log contract)

variable {U V : Type} (s : Exchange U V) (journal : Journal)

variable {K : Type} [DecidableEq K] {groups width : Nat}
variable (key : K) (sources : Sources K groups width)

variable (c : Case K)

variable [DecidableEq U] (b : Bond K U)
local notation "I" => delay s journal file key c
local notation "Price" => vendor s journal file c.day
local notation "Run" => BookExchangeCuts.check delta f g a m mail gs x xs detail prices limit i day r t pool primary priority j file extra os s journal

variable (y : Nat) (report : Report U) (w : BookWarningCuts.File)
variable (facts : BookDischargeCuts.Facts K U) (demand : Nat)
local notation "Base" => BookWarningCuts.grounded part objected intact yes seq delta f g a m mail gs x xs detail prices limit i day r t pool primary priority j file extra os s journal key sources c b y report w
local notation "Pmt" => BookWarningCuts.pair b key s.customer s.provider Price c.day w
local notation "Simple" => (((((Run && (inWindow file c && test c key I)) &&
      (b.terms.selects key s.customer s.provider &&
        accepts b key s.customer s.provider c.day Price c y)) &&
      scan b key s.customer s.provider Price c [] report y w.credit w.credit) &&
      (inspectOrder report y w.credit w.debtorCash b key s.customer s.provider Price c &&
       BookWarningCuts.check b key s.customer s.provider Price c.day w)) &&
     priceCheck file s journal key c w)

variable (doc : Document K U) (currency : K) (feed : Feed K) (latent : Nat)
  (path : Path) (raw adjusted : Nat)
local notation "Debt" => BookWarningCuts.dispute b key s.customer s.provider Price
local notation "Sheet" => BookDischargeCuts.shared part objected intact yes seq delta f g a m mail gs x xs detail prices limit i day r t pool primary priority j file extra os s journal key sources c b y report w facts demand
local notation "Quote" => compareAmounts doc b.terms Debt currency c.day b.ledger feed latent demand

def shared := Sheet ∧ result doc b.terms Debt currency c.day b.ledger feed latent demand path raw adjusted
local notation "Applied" => BookPromiseCuts.shared part objected intact yes seq delta f g a m mail gs x xs detail prices limit i day r t pool primary priority j file extra os s journal key sources c b y report w facts demand doc currency feed latent path raw adjusted

theorem decision105 :
    ((Simple && BookDischargeCuts.check facts Pmt b.loss c.day Price demand) &&
      decide (Quote = some (path,raw,adjusted))) = true ↔ Applied := by
  rw [Bool.and_eq_true,BookDischargeCuts.decision105 part objected intact yes seq delta f g a m mail gs x xs detail prices limit i day r t pool primary priority j file extra os s journal key sources c b y report w facts demand,decide_eq_true_eq,
    exactResult,shared]

theorem compare105 (h : Applied) :
    Quote = some (path,raw,adjusted) ∧
    BookDischargeCuts.justified facts (Pmt).opening b.demand b.loss c.day Price demand :=
  ⟨(exactResult ..).mpr h.2,(BookDischargeCuts.principal105 part objected intact yes seq delta f g a m mail gs x xs detail prices limit i day r t pool primary priority j file extra os s journal key sources c b y report w facts demand h.1).1⟩

theorem unique105 (h : Applied) (p : Path) (v w' : Nat)
    (k : BookPromiseCuts.shared part objected intact yes seq delta f g a m mail gs x xs detail prices limit i day r t pool primary priority j file extra os s journal key sources c b y report w facts demand doc currency feed latent p v w') :
    path = p ∧ raw = v ∧ adjusted = w' := by
  have left := (compare105 part objected intact yes seq delta f g a m mail gs x xs detail prices limit i day r t pool primary priority j file extra os s journal key sources c b y report w facts demand doc currency feed latent path raw adjusted h).1
  have right := (exactResult ..).mpr k.2
  simpa using left.symm.trans right

end Obligations.Audit.BookPromiseCuts
