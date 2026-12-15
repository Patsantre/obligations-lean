import Audit.BookCashShiftJoint
import Audit.StatutoryDebtConsistency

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
open ClaimTransfer.Priority
variable (x : Contest K P)
variable (e : Receipt K P)
open DebtAssumption
variable (out : Totals) (u : Shift K P)
variable (choice : Option Nat) (breach : Bool) (effect : Effect) (risk : Risk K P)

structure Paid (K : Type) where
  id : K
  time : Moment
  amount : Nat

structure Estate (K P : Type) where
  event : K
  heir : P
  value : Option Nat
  occurred : Moment
  accepted : Moment
  cut : Moment
  known : Moment
  payments : List (Paid K)
  other : List (Paid K)

variable (b : Running K P out.due) (v : Decision) (h : Estate K P)

def inherited : Source K P Unit :=
  let prior := source g p a r c out u
  {prior with claim := {prior.claim with debtor := u.incoming,quantity := b.account.remaining}, time := u.cut,through := h.cut}

def estateFile : StatutoryDebt.Case K P Unit :=
  let event := ClaimTransfer.Statutory.Evidence.decided true h.occurred
  let acceptance := ClaimTransfer.Statutory.Evidence.decided true h.accepted
  {ref := ⟨contractId p,contractId p,h.event,u.incoming,c.buyer,h.occurred⟩,
   debt := inherited g p a r c out u b h,
   ground := .inheritance event event acceptance [⟨h.heir,acceptance,h.value⟩],
   establishedThrough := h.known,
   journal := h.payments.map fun y =>
     ⟨contractId p,y.id,y.time,.external ⟨h.heir,c.buyer,(),y.amount,.principal⟩⟩,
   otherEstatePayments := h.other.map fun y => ⟨h.event,y.id,y.time,(h.heir,y.amount)⟩}

def estateCase : Assessment (StatutoryDebtConsistency.History K P Unit) Unit :=
  ⟨⟨estateFile g p a r c out u b h,h.heir,h.value,h.accepted⟩,h.cut,h.known,()⟩

def datedEstate :=
  u.cut.before h.occurred = true ∧ h.cut.before h.occurred = false ∧
  h.known.before h.cut = false ∧ h.accepted.before h.occurred = false ∧
  h.known.before h.accepted = false ∧ h.heir ≠ c.buyer ∧ h.heir ≠ u.incoming ∧
  let rows := h.payments ++ h.other
  BookWires.once (rows.map Paid.id) = true ∧
  rows.all (fun y => !y.time.before h.occurred && !h.cut.before y.time &&
    !(reserved g p x ++ u.journal.map ClaimTransfer.Entry.id).contains y.id) = true

instance estateDecidable : Decidable (datedEstate g p c x u h) := by
  unfold datedEstate
  dsimp only
  infer_instance

theorem estate_valid (ok : orderly g p r c x out u) (dates : datedEstate g p c x u h) :
    (StatutoryDebtConsistency.model K P Unit Nat).admissible (estateCase g p a r c out u b h) := by
  obtain ⟨afterCut,occurred,known,accepted,visible,creditor,predecessor,_⟩ := dates
  have clock : h.cut.before u.cut = false ∧ h.occurred.before u.cut = false ∧
      h.occurred ≠ u.cut ∧ h.known.before h.occurred = false := by
    simp [Moment.before] at afterCut occurred known ⊢
    refine ⟨by omega,by omega,?_,by omega⟩
    intro eq
    rw [eq] at afterCut
    omega
  have self (t : Moment) : t.before t = false := by simp [Moment.before]
  have key := (preserved g.wires a p.tender.contract).2.2.1.symm
  refine ⟨rfl,rfl,⟨key,key,rfl,rfl⟩,⟨ok.2.2.2.2.2.1,creditor,predecessor⟩,
    ⟨clock.1,known,clock.2.1,?_,self _,self _⟩,accepted,visible,clock.2.2.2⟩
  change (!false && h.occurred == u.cut) = false
  simp [clock.2.2.1]

def estateBalance := (estateFile g p a r c out u b h).balance h.cut h.known (fun _ n => n)

def inheritedLaw :=
  let f := estateFile g p a r c out u b h
  ∃ q, Witness (StatutoryDebtConsistency.model K P Unit Nat) (estateCase g p a r c out u b h) q ∧
    q.1 = ⟨.passed,[⟨h.heir,.estate h.value⟩],some h.occurred⟩ ∧
    (∀ n m, q.2.1 n m = (StatutoryDebt.Holder.mk h.heir (.estate h.value)).amount n m) ∧
    ∀ votes, ({f with assents := votes}).balance h.cut h.known (fun _ n => n) =
      q.2.2 (fun _ n => n)

theorem estate_read (ok : orderly g p r c x out u) (dates : datedEstate g p c x u h) :
    inheritedLaw g p a r c out u b h := by
  obtain ⟨q,w⟩ := StatutoryDebtConsistency.inheritance_realizable
    (estateCase g p a r c out u b h) (estate_valid g p a r c x out u b h ok dates)
  have title : q.1 = ⟨.passed,[⟨h.heir,.estate h.value⟩],some h.occurred⟩ := by
    rw [w.1.1]
    exact if_neg (by change ¬ h.cut.before h.occurred = true; rw [dates.2.1]; decide)
  refine ⟨q,w,title,?_,fun votes => w.2 votes (0,0,fun _ n => n) (.balance _) rfl⟩
  intro n m
  have eq : (estateFile g p a r c out u b h).atTime h.cut h.known = .ok q.1 := w.2 [] (n,m,fun _ k => k) (.transition _) rfl
  rw [title] at eq
  exact Eq.symm (w.2 [] (n,m,fun _ k => k) (.liability _)
    ⟨_,_,eq,.head _,rfl⟩)

end Obligations.Audit.BookCash
