import Audit.BookCashCheck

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

def fixed := ∀ n ∈ NoticeCopies.letters r.copies, n.delivery ≠ .unproved

theorem fixed_list {t : Moment} {xs ys : List (ClaimTransfer.Notice K P)}
    (known : ∀ n ∈ xs, n.delivery ≠ .unproved)
    (completion : NoticeScenarios.Completion t xs ys) : ys = xs := by
  induction completion with
  | nil => rfl
  | fixed _ _ ih => rw [ih (fun x hx => known x (.tail _ hx))]
  | missing e _ | delivered e _ _ _ => exact False.elim (known _ (.head _) e)

structure Balances where
  holder : Nat
  retained : Nat
  discharged : Nat
  excess : Nat
  deriving DecidableEq, Repr

def balances {face : Nat} (b : ClaimTransfer.ChainState K P face) : Balances :=
  ⟨b.account.holderBalance,b.account.retained,b.account.discharged,b.account.otherUnapplied⟩

def balancesAt (t : Moment) :=
  (TurnoverCalendar.ledger (FundedSeries.book (history g p a) r)
    (NoticeCopies.letters r.copies) t).toOption.map balances

theorem forced (known : fixed r)
    (b : Assessment (FundedApplications.Input K P) Unit) (y : Continuation g p a r ds)
    (legal : (FundedApplications.model (history g p a) r ev (cut ds)).admissible b)
    (w : Witness (FundedApplications.model (history g p a) r ev (cut ds)) b y)
    (j : Dates ds) :
    balancesAt g p a r (cut ds j) = some (balances (y.views j).state) := by
  have eq := fixed_list known legal.1.2.2.2.2.1
  obtain ⟨⟨_,_,views⟩,_⟩ := (ParagraphSources.Applications.dated_iff ..).mp w
  have read := (views j).2.1
  rw [eq] at read
  unfold balancesAt
  rw [read]
  rfl

def reported (choice : Option Nat) (target : Moment → Balances) :=
  follows g p z days r ∧ Covered qs ds ∧
  ∃ x b y, Witness (BookCash.model g p a z days) (date g) x ∧
    x.1.sanctions.choice = choice ∧
    (FundedApplications.model (history g p a) r ev (cut ds)).admissible b ∧
    Witness (FundedApplications.model (history g p a) r ev (cut ds)) b y ∧
    answer (history g p a) r qs ds y ∧ conserved g p a days r ds x y ∧
    ∀ j, balances (y.views j).state = target (cut ds j)

theorem report_exact (ok : inputs g p a z days) (known : fixed r)
    (choice : Option Nat) (target : Moment → Balances) :
    reported g p a z days r ev qs ds choice target ↔
      check g p a z days r ev qs ds choice = some true ∧
      ds.all (fun d => balancesAt g p a r d.cut == some (target d.cut)) = true := by
  rw [check_exact g p a z days r ev qs ds ok,List.all_eq_true]
  simp only [beq_iff_eq]
  constructor
  · rintro ⟨f,c,x,b,y,v,pick,legal,w,ans,link,all⟩
    refine ⟨⟨f,c,x,v,pick,b,y,legal,w,ans,link⟩,?_⟩
    intro d mem
    exact (forced g p a r ev ds known b y legal w ⟨d,mem⟩).trans
      (congrArg some (all ⟨d,mem⟩))
  · rintro ⟨⟨f,c,x,v,pick,b,y,legal,w,ans,link⟩,all⟩
    refine ⟨f,c,x,b,y,v,pick,legal,w,ans,link,?_⟩
    intro j
    exact Option.some.inj ((forced g p a r ev ds known b y legal w j).symm.trans
      (all j.val j.property))

end Obligations.Audit.BookCash
