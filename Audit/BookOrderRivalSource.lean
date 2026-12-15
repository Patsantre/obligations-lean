import Audit.BookOrderRivalJoint
namespace Obligations.Audit.BookFill.Documents
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Party : Type}
variable [DecidableEq Party]
  (p : ConsecutivePayments String Party) (q : BookSanctions.Case String Party)
  (terms : Terms) (xs : Lawsuits String Party)
variable (b other : Nat) (c : BookPayments.Contract) (a : Nat)
  (out : PostedPayments String Party) (cut : Moment) (day amount : Nat)
variable (x : Option Nat) (comparison : Nat)
variable (u : PerformerConsistency.History String Party) (f : Moment → Responsibility.Facts String)
  (closed : Option Moment)
variable (hearing : Surety.Hearing String Party) (pool : Surety.Balances) (cash : Nat)
variable (onDay : Nat) (d : Surety.Distribution)
local notation "B" => receive out onDay d
variable (m : Resale String Party)
variable (g : DealFacts String Party) (acct : Collection String Party d)

open Sales.Timed.OrderAudit.Timeline.Rival
variable {X : Type} {V : X → Type}
variable (s : Supply String Party (titleFields String Party V) afterTitle)
local notation "J" => withTitle p d m onDay cut g acct s
local notation "Y" => plus p b other c (withCharges p q (withOffset q x comparison (withActor q u f closed (withBond p hearing B pool cash (withIV p b cut d m J)))))
set_option maxHeartbeats 1500000

def riskInput {Party X : Type} [DecidableEq Party] {V : X → Type}
    (terms : Terms) (r : Profile) (t : Item String Party V (titleRoot .risk)) : Identity.Question :=
  ⟨titleRoot .risk,t.src.args,input t terms [] r⟩

theorem read_risk {r : Profile} (file : Identity.Case String Party r) :
    Identity.query file [] (titleRoot .risk) =
      riskInput file.terms r (file.rows (titleRoot .risk) (by rfl)) := by
  exact congrArg (riskInput file.terms r)
    (lookup file.p file.out file.a file.b file.other file.cut file.day file.amount
      file.terms file.rows (titleRoot .risk) (by rfl))

private theorem skipAdded {Id Party X : Type} {VV : X → Type} {need : Paragraph → Prop}
    (k : Paragraph) (i : Item Id Party VV k) (s : Supply Id Party VV (exceptFor need k))
    (q : Paragraph) (h : need q) (e : q ≠ k) : add k i s q h = s q ⟨h,e⟩ := by
  simp only [add,dif_neg e]

theorem risk_source (r : Profile) : riskInput terms r (Y (titleRoot .risk) (by rfl)) =
    riskQuestion ⟨p,d,m,onDay,cut,g⟩ := by
  have one : Y (titleRoot .risk) (by rfl) = titleItem p d m onDay cut g acct V .risk := by
    have h := needTitle .risk
    unfold plus withCharges withOffset withActor withBond withIV withTitle
    refine Eq.trans (skipAdded _ _ _ _ _ h.1.1.1.1.1.1.1.1.1.1.1.1.1.2) ?_
    refine Eq.trans (skipAdded _ _ _ _ _ h.1.1.1.1.1.1.1.1.1.1.1.1.2) ?_
    refine Eq.trans (skipAdded _ _ _ _ _ h.1.1.1.1.1.1.1.1.1.1.1.2) ?_
    refine Eq.trans (skipAdded _ _ _ _ _ h.1.1.1.1.1.1.1.1.1.1.2) ?_
    refine Eq.trans (skipAdded _ _ _ _ _ h.1.1.1.1.1.1.1.1.1.2) ?_
    refine Eq.trans (skipAdded _ _ _ _ _ h.1.1.1.1.1.1.1.1.2) ?_
    refine Eq.trans (skipAdded _ _ _ _ _ h.1.1.1.1.1.1.1.2) ?_
    refine Eq.trans (skipAdded _ _ _ _ _ h.1.1.1.1.1.1.2) ?_
    refine Eq.trans (skipAdded _ _ _ _ _ h.1.1.1.1.1.2) ?_
    refine Eq.trans (skipAdded _ _ _ _ _ h.1.1.1.1.2) ?_
    refine Eq.trans (skipAdded _ _ _ _ _ h.1.1.1.2) ?_
    refine Eq.trans (skipAdded _ _ _ _ _ h.1.1.2) ?_
    refine Eq.trans (skipAdded _ _ _ _ _ h.1.2) ?_
    refine Eq.trans (skipAdded _ _ _ _ _ h.2) ?_
    exact inserted titleRoot _ _ distinctTitle .risk h
  rw [one]
  rfl
end Obligations.Audit.BookFill.Documents
