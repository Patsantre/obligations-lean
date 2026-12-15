import Audit.BookRevaluationCase

namespace Obligations.Audit.BookRevaluation
open Consistency Composition PaymentAllocation PaymentComponents DesignatedPayment WireConsistency
open BookWires BookPayments BookReadings WireBook
open Surety (Moment)
variable {K P I B L : Type} {s : Sales K P I} [DecidableEq K] [DecidableEq B]
  [DecidableEq P]
open BookSanctions
variable (g : Dossier s B L) (days : Series)

def date := BookReadings.assess (BookPayments.date g.horizon) g.profile

def model : Model Unit Profile Rule Rule (Series × Answer K P → Prop) (Series × Answer K P) where
  admissible b := b = date g ∧ ∃ zs, inputs g zs
  possible _ x := calendar g = .ok x.1
  derives _ n topic law := n = topic ∧ law = fun x => rule g x.1 x.2 n
  satisfies x _ law := law x
  gap _ t := match t with
    | .sanction | .limit => ∃ zs, calendar g = .ok zs ∧ BookSanctions.gap (docket g zs) .court
    | .bank => ∃ i day, day ≤ g.horizon.cut.day ∧
        BookCurrency.rate g.profile (terms (g.fx i) day) = none
    | _ => False

theorem witness_iff (x : Answer K P) :
    Witness (model g) (date g) (days,x) ↔ calendar g = .ok days ∧ ∀ t, rule g days x t := by
  constructor
  · intro w
    exact ⟨w.1,fun t => w.2 t t _ ⟨rfl,rfl⟩⟩
  · rintro ⟨ok,all⟩
    refine ⟨ok,?_⟩
    rintro n _ _ ⟨rfl,rfl⟩
    exact all n

theorem complete_rules (ok : conditions g days) (choice : Option Nat)
    (legal : allowed (docket g days) choice) :
    ∃ x : Answer K P, x.sanctions.choice = choice ∧ ∀ t, t ≠ Rule.bank → rule g days x t := by
  let q := docket g days
  obtain ⟨_,useOk,markOk,valid,limitOk,link,single,same,full⟩ := ok
  obtain ⟨san,sw,pick⟩ := (BookSanctions.extend q valid choice).mpr legal
  obtain ⟨claims,iw⟩ := DefaultInterestConsistency.interest_realizable _ valid.1
  obtain ⟨lim,lw⟩ := LiabilityCapConsistency.limit_realizable _ limitOk
  obtain ⟨initial,original,net,loss⟩ :=
    BookLoss.before_registered q valid g.conduct link single g.original same full
  obtain ⟨credit,remaining,_⟩ := BookLoss.fault q valid g.conduct link
  obtain ⟨b,bw,debt,_,afterPay,_⟩ :=
    BookUse.interest_first g.wires g.horizon g.previous g.useTerms g.first useOk
  obtain ⟨z,e,posted⟩ := post g.wires g.profile g.fx _ g.first markOk
  refine ⟨⟨claims,san,lim,initial,b⟩,pick,?_⟩
  intro t ne
  cases t with
  | bank => exact False.elim (ne rfl)
  | interest => exact iw
  | sanction => exact ⟨sw,BookSanctions.agree q _ _ iw.1 sw,rfl⟩
  | loss => exact ⟨original,credit,net,loss,remaining,(BookLoss.exact_result q valid _).mpr rfl⟩
  | limit => exact ⟨lw,BookLoss.agree_limit q valid g.limit limitOk lw _⟩
  | usePayment =>
    refine ⟨bw,debt,afterPay,z,e,?_⟩
    rw [posted.2.1]
    exact afterPay.symm

theorem extend (ok : inputs g days) (choice : Option Nat) :
    (∃ x, Witness (model g) (date g) (days,x) ∧ x.sanctions.choice = choice) ↔
      allowed (docket g days) choice := by
  constructor
  · rintro ⟨x,v,rfl⟩
    have result := ((witness_iff ..).mp v).2 .sanction
    exact result.1.1
  · intro legal
    obtain ⟨x,pick,all⟩ := complete_rules g days ok.2 choice legal
    refine ⟨x,(witness_iff ..).mpr ⟨ok.1,?_⟩,pick⟩
    intro t
    by_cases eq : t = .bank
    · subst t
      exact (iff_window g.wires g.profile g.fx g.contract g.episode _ _).mp ok.1
    · exact all t eq

theorem joint : JointlyRealizable (model g) := by
  rintro a ⟨rfl,zs,valid⟩
  obtain ⟨choice,p⟩ := exists_choice (docket g zs) valid.2.2.2.2.1
  obtain ⟨x,v,_⟩ := (extend g zs valid choice).mpr p
  exact ⟨_,v⟩

theorem choices (ok : inputs g days) :
    ∃ bounds, BookSanctions.domain (docket g days) = .ok bounds ∧ ∀ n,
      bounds.admits n ↔ ∃ out, Witness (model g) (date g) out ∧ out.2.sanctions.choice = n := by
  obtain ⟨bounds,read,range⟩ := domain_exact (docket g days) ok.2.2.2.2.1
  refine ⟨bounds,read,?_⟩
  intro n
  rw [← range,← extend g days ok]
  constructor
  · rintro ⟨x,v,e⟩
    exact ⟨(days,x),v,e⟩
  · rintro ⟨⟨zs,x⟩,v,e⟩
    have eq : zs = days := Except.ok.inj (v.1.symm.trans ok.1)
    subst zs
    exact ⟨x,v,e⟩

end Obligations.Audit.BookRevaluation
