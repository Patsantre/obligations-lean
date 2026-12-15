import Audit.BookCashSaleRules

namespace Obligations.Audit.BookCash
open Consistency Composition PaymentAllocation DesignatedPayment BookWires BookRevaluation
open RecipientPayment ThirdPartyPayment
open Surety (Moment)
variable {K P I B L Q R : Type} {s : Sales K P I} [DecidableEq K] [DecidableEq B] [DecidableEq P]
variable (g : Dossier s B L) (p : Cash s Q R)
open BookRevaluation (Position)
open WireBook WireConsistency
variable (a z : Position) (days : Series)
open FundedSeries FundedSearch ThirdPartyCalendar
open ClaimTransfer.Bargain NoticeDiagnosis
open ReceiptCalendar (Demand)
variable {D : Type} [DecidableEq D] (r : Register D K P)
variable (ev : List (Attribution K P)) (qs : List (Observation P)) (ds : List Demand)
open ClaimTransfer
open ClaimTransfer.Formality
variable (c : Sale K P)

def schedule :=
  ∀ t, r.through.before t = false →
    ∃ o, Witness FutureAssignmentConsistency.model (futureCase g p a r c t) o ∧
      ∀ m, o = .identified (if c.facts.agreed.before (available g p a r)
        then .futureAcquisition else .existing) m ↔
        t.before (saleTime g p a r c) = false ∧ m = saleTime g p a r c

def granted {n : Nat} (b : ChainState K P n) : Bool :=
  let q := (soldClaim g p a r).quantity
  b.stages.getLast?.any (fun row => row.proposal == (resale g p a r c).proposal &&
    row.finding == .passed && row.quantity == q && row.byIdentity == 0) &&
  b.account.holder == c.buyer && b.account.holderBalance == q

def recordedSale :=
  let h := history g p a
  (TurnoverCalendar.ledger (FundedSeries.book h r) (NoticeCopies.letters r.copies)
    (saleTime g p a r c)).toOption.any (granted g p a r c)

def transfer (choice : Option Nat) (breach : Bool) (effect : Effect) :=
  follows g p z days r ∧ Covered qs ds ∧
  schedule g p a r c ∧ admission g p a r c breach ∧ form g p a r c effect ∧
  ∃ x b y, Witness (BookCash.model g p a z days) (date g) x ∧
    x.1.sanctions.choice = choice ∧
    (FundedApplications.model (history g p a) r ev (cut ds)).admissible b ∧
    Witness (FundedApplications.model (history g p a) r ev (cut ds)) b y ∧
    answer (history g p a) r qs ds y ∧ conserved g p a days r ds x y ∧
    x.2.money.third.acquiredPrincipal = (soldClaim g p a r).quantity ∧
    ∃ j, cut ds j = saleTime g p a r c ∧ granted g p a r c (y.views j).state = true

theorem at_sale (known : fixed r)
    (b : Assessment (FundedApplications.Input K P) Unit) (y : Continuation g p a r ds)
    (legal : (FundedApplications.model (history g p a) r ev (cut ds)).admissible b)
    (w : Witness (FundedApplications.model (history g p a) r ev (cut ds)) b y)
    (j : Dates ds) (time : cut ds j = saleTime g p a r c) :
    recordedSale g p a r c = granted g p a r c (y.views j).state := by
  have eq := fixed_list known legal.1.2.2.2.2.1
  obtain ⟨⟨_,_,views⟩,_⟩ := (ParagraphSources.Applications.dated_iff ..).mp w
  have read := (views j).2.1
  rw [eq,time] at read
  unfold recordedSale
  dsimp only
  rw [read]
  rfl

theorem transfer_exact (ok : inputs g p a z days) (known : fixed r) (valid : scope g p a r c)
    (choice : Option Nat) (breach : Bool) (effect : Effect) :
    transfer g p a z days r ev qs ds c choice breach effect ↔
      check g p a z days r ev qs ds choice = some true ∧
      broken g p a r c = breach ∧ reviewForm g p a r c = true ∧ result g p a r c = .ok effect ∧
      recordedSale g p a r c = true ∧ ds.any (fun d => d.cut == saleTime g p a r c) = true := by
  rw [check_exact g p a z days r ev qs ds ok,List.any_eq_true]
  simp only [beq_iff_eq]
  unfold transfer
  rw [form_exact g p a r c valid]
  constructor
  · rintro ⟨f,cov,_,ban,⟨formOk,e⟩,x,b,y,v,pick,legal,w,ans,link,_,j,t,gr⟩
    have pos := ((ThirdPartyTitle.positive_iff _).mp legal.1.2.2.1.2.2.2).2
    exact ⟨⟨f,cov,x,v,pick,b,y,legal,w,ans,link⟩,(admission_exact g p a r c pos breach).mp ban,
      formOk,e,(at_sale g p a r ev ds c known b y legal w j t).trans gr,j.val,j.property,t⟩
  · rintro ⟨⟨f,cov,x,v,pick,b,y,legal,w,ans,link⟩,ban,formOk,e,gr,d,mem,t⟩
    have ready := legal.1.2.2.1
    have pos := ((ThirdPartyTitle.positive_iff _).mp ready.2.2.2).2
    have snap := ((ParagraphSources.Applications.dated_iff ..).mp w).1.1
    have share := (figures _ _ _ ready snap).1
    let j : Dates ds := ⟨d,mem⟩
    exact ⟨f,cov,exact_time g p a r c valid,(admission_exact g p a r c pos breach).mpr ban,
      ⟨formOk,e⟩,x,b,y,v,pick,legal,w,ans,link,link.1.2.2.trans share,j,t,
      (at_sale g p a r ev ds c known b y legal w j t).symm.trans gr⟩

end Obligations.Audit.BookCash
