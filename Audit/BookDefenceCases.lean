import Audit.BookDefenceFamily
namespace Obligations.Audit.BookDefence
open PluralObligation
open Account (ExternalEvent)
variable {n face : Nat} {G I : Type}

structure Cases (I G : Type) where
  hearing : I → Hearing 2 G
  events : I → List (ExternalEvent 2)
  party : G → Fin 2 → Prop
  accept : I → Prop
  reject : I → Prop
  confirmed : G → Prop
  excluded : G → Prop

variable (d : Cases I G)

def analyse (test : Fin 2 → Prop) : Family I G where
  basic i := test (d.hearing i).defendant ∧ 0 < (d.hearing i).amount ∧
    (d.hearing i).amount ≤ 10 - BookDemand.cash (d.events i)
  used i := invoked d.party (d.hearing i)
  accept := d.accept
  reject := d.reject
  confirmed := d.confirmed
  excluded := d.excluded

def ready :=
  (∀ i, BookDemand.positive (d.events i) ∧ BookDemand.need (d.events i) ≤ 10) ∧
  constraints (analyse d (fun j => j = 0))

def checkAt (test : Fin 2 → Prop) (s : G → Prop) (i : I) :=
  let h := d.hearing i
  test h.defendant ∧ 0 < h.amount ∧
    h.amount ≤ (BookDemand.replay BookDemand.base (d.events i)).claimAmount h.defendant ∧
    ¬ opposed d.party s h

def realizesCases (test : Fin 2 → Prop) :=
  (∀ i, BookDemand.valid BookDemand.base (d.events i)) ∧
  ∃ s : G → Prop, (∀ g, d.confirmed g → s g) ∧ (∀ g, s g → ¬ d.excluded g) ∧
    (∀ i, d.accept i → checkAt d test s i) ∧ (∀ i, d.reject i → ¬ checkAt d test s i)

theorem at_cut (test : Fin 2 → Prop) (s : G → Prop) (i : I) :
    checkAt d test s i ↔ passes (analyse d test) s i := by
  have b : BookDemand.base.remaining = 10 := rfl
  simp only [checkAt,passes,analyse,BookDemand.each_debtor,b,opposed,and_assoc]

theorem cases_iff (test : Fin 2 → Prop) (e : ∀ j, test j ↔ j = 0) :
    realizesCases d test ↔ ready d := by
  have eq : test = fun j => j = 0 := funext (fun j => propext (e j))
  have b : BookDemand.base.remaining = 10 := rfl
  rw [eq]
  simp only [realizesCases,BookDemand.exact_threshold,b,at_cut,ready,← family_iff,fits]
  rfl

open BookFill BookFill.ChargeTests Consistency Composition
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
local notation "J" => groupBlock groupCase
local notation "T" => BookReadings.Terms.mk none IndependentGuarantee.AssignmentClause.prohibited
variable (y : Block.values J)


def defended := realizesCases d (fun j => (y .joint).passes j 10)

theorem defended_iff (h : Block.solved T BookReadings.sarbash J (groupSource groupCase) y) :
    defended d y ↔ ready d := by
  obtain ⟨_,_,_,_,_,yes,no⟩ := shares_test y h
  apply cases_iff
  intro j
  refine Fin.cases ?_ (fun k => ?_) j
  · exact iff_of_true yes rfl
  refine Fin.cases ?_ (fun l => Fin.elim0 l) k
  exact iff_of_false no (by decide)

end Obligations.Audit.BookDefence
