import Audit.BookCashRaceBalance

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

theorem no_duplicate (known : fixed r)
    (choice : Option Nat) (breach : Bool) (effect : Effect)
    (sale : transfer g p a z days r ev qs ds c choice breach effect)
    (j : Dates ds) (time : cut ds j = r.through)
    (out : Totals) (books : sameBooks g p a days r c x e out) :
    out.due + out.discharged = (winner g p a r c).units := by
  obtain ⟨_,_,_,_,_,res,b,y,_,_,legal,w,_,preserved,amount,_⟩ := sale
  obtain ⟨doc,v,last,_,_,read,fit⟩ := books
  have eq := Except.ok.inj (read.symm.trans (final_read g p a r ev ds known b y legal w j time))
  subst last
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,left,paid,_,kept⟩ := fit
  have both := (preserved.2.2.2.2.2 j).2
  rw [amount] at both
  change out.due + out.discharged = (soldClaim g p a r).quantity
  have bound := (y.views j).state.account.withinRemaining
  change (y.views j).state.account.remaining - (y.views j).state.account.retained = out.due at left
  omega

def resolve (choice : Option Nat) (breach : Bool) (effect : Effect)
    (risk : Risk K P) (out : Totals) : Option Bool := do
  if ds.any (fun d => d.cut == r.through) then
    let ok ← verifySale g p a z days r ev qs ds c choice breach effect
    let v ← readRisk g p a r c x e
    let same ← compareBooks g p a days r c x e out
    return ok && (v == risk) && same
  else none

def verdict (choice : Option Nat) (breach : Bool) (effect : Effect)
    (risk : Risk K P) (out : Totals) :=
  scope g p a r c ∧ fixed r ∧ transfer g p a z days r ev qs ds c choice breach effect ∧
  riskLaw g p a r c x e risk ∧ sameBooks g p a days r c x e out ∧
  (∃ j, cut ds j = r.through) ∧ out.due + out.discharged = risk.earlier.units

theorem resolve_exact (ok : inputs g p a z days)
    (choice : Option Nat) (breach : Bool) (effect : Effect)
    (risk : Risk K P) (out : Totals) :
    resolve g p a z days r ev qs ds c x e choice breach effect risk out = some true ↔
      verdict g p a z days r ev qs ds c x e choice breach effect risk out := by
  have spec : resolve g p a z days r ev qs ds c x e choice breach effect risk out = some true ↔
      verifySale g p a z days r ev qs ds c choice breach effect = some true ∧
      readRisk g p a r c x e = some risk ∧ compareBooks g p a days r c x e out = some true ∧
      ds.any (fun d => d.cut == r.through) = true := by
    unfold resolve
    split
    · rename_i h
      cases verifySale g p a z days r ev qs ds c choice breach effect <;>
        cases readRisk g p a r c x e <;> cases compareBooks g p a days r c x e out <;>
        simp [h,bind,Option.bind,pure,and_assoc]
    · rename_i h; simp [h]
  rw [spec,verify_exact g p a z days r ev qs ds c ok,risk_exact,compare_exact,List.any_eq_true]
  simp only [beq_iff_eq]
  constructor
  · rintro ⟨⟨sc,known,sale⟩,law,books,d,mem,time⟩
    refine ⟨sc,known,sale,law,books,⟨⟨d,mem⟩,time⟩,?_⟩
    obtain ⟨_,_,_,_,_,_,_,_,first,_⟩ := law
    rw [first]
    exact no_duplicate g p a z days r ev qs ds c x e known choice breach effect sale ⟨d,mem⟩ time out books
  · rintro ⟨sc,known,sale,law,books,⟨j,time⟩,_⟩
    exact ⟨⟨sc,known,sale⟩,law,books,j.val,j.property,time⟩

theorem risk_registered : Paragraphs.Specializes (AssignmentRiskConsistency.model K P Unit)
    (Paragraphs.entry ⟨.succession,10⟩).statement := by
  repeat first | exact .direct | apply Paragraphs.Specializes.typeArg | apply Paragraphs.Specializes.arg

theorem balances_unique (u v : Totals) (l : sameBooks g p a days r c x e u)
    (h : sameBooks g p a days r c x e v) : u = v := by
  obtain ⟨_,_,b,_,_,one,_,_,left,_,_,_,_,_,_,_,_,_,_,_,due,paid,received,_⟩ := l
  obtain ⟨_,_,b',_,_,two,_,_,right,_,_,_,_,_,_,_,_,_,_,_,due',paid',received',_⟩ := h
  have eq := Except.ok.inj (one.symm.trans two)
  subst b'
  have rowEq := Option.some.inj (left.symm.trans right)
  have credit : u.credited = v.credited := by
    have same := congrArg ClaimTransfer.Entry.event rowEq
    exact (Posting.protectedAtOther.inj same).2.2
  cases u; cases v
  exact Totals.mk.injEq .. |>.mpr ⟨credit,due.symm.trans due',paid.symm.trans paid',
    received.symm.trans received'⟩

theorem independent_of_knowledge (facts : List (Priority.Knowledge K P)) (complete : Moment)
    (choice choice' : Option Nat) (breach : Bool) (effect : Effect)
    (risk risk' : Risk K P) (u v : Totals)
    (l : verdict g p a z days r ev qs ds c x e choice breach effect risk u)
    (h : verdict g p a z days r ev qs ds c {x with facts,complete} e choice' breach effect risk' v) :
    u = v ∧ risk.earlier = risk'.earlier ∧ risk.amountPaid = risk'.amountPaid ∧
      risk.paidTo = risk'.paidTo := by
  have eq := balances_unique g p a days r c x e u v l.2.2.2.2.1 h.2.2.2.2.1
  obtain ⟨_,_,_,_,_,_,_,_,a1,b1,c1⟩ := l.2.2.2.1
  obtain ⟨_,_,_,_,_,_,_,_,a2,b2,c2⟩ := h.2.2.2.1
  exact ⟨eq,a1.trans a2.symm,c1.trans c2.symm,b1.trans b2.symm⟩

end Obligations.Audit.BookCash
