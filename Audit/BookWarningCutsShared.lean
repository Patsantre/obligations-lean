import Audit.BookWarningCutsJob
namespace Obligations.Audit.BookWarningCuts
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
local notation "Base" => BookSubrogCuts.shared part objected intact yes seq delta f g a m mail gs x xs detail prices limit i day r t pool primary priority j file extra os s journal key sources c b y [] report w.credit w.credit
local notation "Proof" => proofOrder report y w.credit w.debtorCash b key s.customer s.provider Price c I
local notation "T" => pair b key s.customer s.provider Price c.day w

def shared := Base ∧ Proof ∧ justified b key s.customer s.provider Price c.day w

local notation "Sheet" => shared part objected intact yes seq delta f g a m mail gs x xs detail prices limit i day r t pool primary priority j file extra os s journal key sources c b y report w

theorem decision105 :
    ((((Run && (inWindow file c && test c key I)) &&
      (b.terms.selects key s.customer s.provider &&
        accepts b key s.customer s.provider c.day Price c y)) &&
      scan b key s.customer s.provider Price c [] report y w.credit w.credit) &&
      (inspectOrder report y w.credit w.debtorCash b key s.customer s.provider Price c &&
       check b key s.customer s.provider Price c.day w)) = true ↔ Sheet := by
  rw [Bool.and_eq_true,BookSubrogCuts.decision105 part objected intact yes seq delta f g a m mail gs x xs detail prices limit i day r t pool primary priority j file extra os s journal key sources c b y [] report w.credit w.credit,
    Bool.and_eq_true,checkExact,shared]
  constructor
  · rintro ⟨h,u,v⟩
    exact ⟨h,(inspectExact report y w.credit w.debtorCash b key s.customer s.provider Price c I
      h.1.2.2.1 ((BookGuarantor.selection ..).mpr h.1.2.1) h.1.1.2.2).mp u,v⟩
  rintro ⟨h,u,v⟩
  exact ⟨h,(inspectExact report y w.credit w.debtorCash b key s.customer s.provider Price c I
    h.1.2.2.1 ((BookGuarantor.selection ..).mpr h.1.2.1) h.1.1.2.2).mpr u,v⟩

theorem payment105 (h : Sheet) :
    ∃ out, (T).post = .ok out ∧
      (w.main ≠ w.alternative → BookWarning.fork w.defence.communication) ∧
      ∃ method a z, (T).elect w.notice (c.day+1) method = .ok a ∧ BookWarning.ledger a w.log = some z ∧
      z.recoveredByDebtor ≤ z.collectedBySurety ∧ w.credit + z.collectedBySurety ≤ w.suretyCash ∧
      ((∀ u, BookWarning.works (c.day+1) out.repeated w.log u → u = method) ↔
        ∃ e ∈ w.log, 0 < e.cash) := by
  obtain ⟨_,_,_,out,run,e,st,_,_,delta⟩ := h
  obtain ⟨_,method,a,z,el,log,u,_,v,eq⟩ := st
  refine ⟨out,run,fun h => (delta.mp h).2.1,method,a,z,el,log,u,?_,eq⟩
  rw [(credited _ _ run).1,e,Nat.add_assoc] at v
  exact Nat.le_of_add_le_add_left v

local notation "Review" => Surety.saleDispute s key (rules .proportional)
  (BookExchangeCuts.view journal file c.day) c.day true

def supportedPrice :=
  ∃ d h, Review = .ok (d,h) ∧
    d.overduePrincipal = w.original.getD Price ∧ d.overduePrincipal - h.suspendedPrice = Price ∧
    w.defence.ground = .suspendedPrice h.suspendedPrice

def priceCheck :=
  match Review, w.defence.ground with
  | .ok (d,h), .suspendedPrice qty =>
      decide (d.overduePrincipal = w.original.getD Price ∧
        d.overduePrincipal - h.suspendedPrice = Price ∧ qty = h.suspendedPrice)
  | _,_ => false

theorem priceExact :
    priceCheck file s journal key c w = true ↔ supportedPrice file s journal key c w := by
  unfold priceCheck supportedPrice
  cases Review with
  | error _ => simp
  | ok x =>
    rcases x with ⟨d,h⟩
    cases w.defence.ground <;> simp
    exact ⟨fun z => ⟨d,h,⟨rfl,rfl⟩,z⟩,fun ⟨_,_,⟨rfl,rfl⟩,z⟩ => z⟩

def grounded := Sheet ∧ supportedPrice file s journal key c w

theorem grounded105 :
    (((((Run && (inWindow file c && test c key I)) &&
      (b.terms.selects key s.customer s.provider &&
        accepts b key s.customer s.provider c.day Price c y)) &&
      scan b key s.customer s.provider Price c [] report y w.credit w.credit) &&
      (inspectOrder report y w.credit w.debtorCash b key s.customer s.provider Price c &&
       check b key s.customer s.provider Price c.day w)) &&
     priceCheck file s journal key c w) = true ↔ grounded part objected intact yes seq delta f g a m mail gs x xs detail prices limit i day r t pool primary priority j file extra os s journal key sources c b y report w := by
  rw [Bool.and_eq_true,decision105 part objected intact yes seq delta f g a m mail gs x xs detail prices limit i day r t pool primary priority j file extra os s journal key sources c b y report w,priceExact,grounded]

end Obligations.Audit.BookWarningCuts
