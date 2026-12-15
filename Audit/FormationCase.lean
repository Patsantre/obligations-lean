import Audit.FormationTimeline

namespace Obligations.Audit.FormationCase
open Formation FormationCheck FormationClaims CreditMoneyCatalog CreditMoneyLife
open CreditMoneyLifeSeries (Results)
open CreditMoneyRegistry (Reading)
open Consistency Composition Surety

variable {P : Type} [DecidableEq P]
abbrev Defences (P : Type) := Key P → Moment → Defence
abbrev Answers (P : Type) := Key P → Moment → Nat → Question P → Prop

def answer (d : Defences P) : Answers P := fun k t n => accepts k n (d k t)

def consistent (os : Sources P) (s : Reading) (xs : List (Slice P)) (d : Defences P)
    (out : Results xs) (reply : Answers P) :=
  FormationHistory.joint os s xs out ∧
  ∀ (i : Index (keys xs)) (v : Single i.val) (r : CreditMoneySeries.Report Unit),
    State.live v r ∈ out i →
    let t := v.frame.time
    let n := (r ()).due
    let facts := d i.val t
    (∃ o, only os i.val o ∧ established o t t) ∧
    (∀ q, reply i.val t n q ↔ n ≠ 0 ∧
      (Obligation.mk i.val.debtor i.val.creditor (.perform n)).MatchesClaim
        q.claimant q.respondent q.requested ∧ facts.current.PassesTwoChecks) ∧
    (∀ ev, facts.event = some ev → n ≠ 0 →
      Witness (FormationClaims.model P) ⟨history i.val n facts.facts ev,t,t,()⟩ (reply i.val t n))

theorem assemble (os : Sources P) (s : Reading) (xs : List (Slice P)) (d : Defences P)
    (out : Results xs) (ok : FormationHistory.joint os s xs out) :
    consistent os s xs d out (answer d) := by
  refine ⟨ok,?_⟩
  intro i v r mem t n facts
  refine ⟨FormationTimeline.origin _ _ _ _ ok i v r mem,principal i.val n facts,?_⟩
  intro ev e nz
  have eq : d i.val t = ⟨facts.facts,some ev⟩ := by
    change facts = _
    rw [← e]
  unfold answer
  rw [eq]
  exact registered _ _ nz _ _ _

theorem exact (os : Sources P) (s : Reading) (xs : List (Slice P)) (d : Defences P) :
    FormationHistory.check os s xs = true ↔ ∃ out reply, consistent os s xs d out reply := by
  rw [FormationHistory.exact]
  constructor
  · rintro ⟨out,h⟩
    exact ⟨out,_,assemble _ _ _ d _ h⟩
  rintro ⟨out,_,h⟩
  exact ⟨out,h.1⟩

theorem unique (os : Sources P) (s : Reading) (xs : List (Slice P)) (d : Defences P)
    {out other : Results xs} {a b : Answers P}
    (h : consistent os s xs d out a) (g : consistent os s xs d other b) :
    out = other ∧ ∀ (i : Index (keys xs)) (v : Single i.val) (r : CreditMoneySeries.Report Unit),
      State.live v r ∈ out i →
      a i.val v.frame.time (r ()).due = b i.val v.frame.time (r ()).due := by
  have eq := CreditMoneyLifeSeries.unique _ _ _ _ h.1.1 g.1.1
  subst other
  refine ⟨rfl,?_⟩
  intro i v r m
  funext q
  exact propext (((h.2 i v r m).2.1 q).trans ((g.2 i v r m).2.1 q).symm)

/-- Одна и та же история для всех сочетаний личных возражений.
Уникальность касается только состояний учёта. -/
theorem allDefences (os : Sources P) (s : Reading) (xs : List (Slice P)) :
    FormationHistory.check os s xs = true ↔
      ∃ out, (∀ d, consistent os s xs d out (answer d)) ∧
        ∀ d other reply, consistent os s xs d other reply → other = out := by
  rw [FormationHistory.exact]
  constructor
  · rintro ⟨out,h⟩
    refine ⟨out,fun d => assemble _ _ _ d _ h,?_⟩
    intro d other reply w
    exact (unique _ _ _ d w (assemble _ _ _ d _ h)).1
  rintro ⟨out,h,_⟩
  exact ⟨out,(h (fun _ _ => ⟨⟨False,False,False⟩,none⟩)).1⟩

theorem noConflict (os : Sources P) (s : Reading) (xs : List (Slice P)) (d : Defences P)
    {out other : Results xs} {a b : Answers P}
    (h : consistent os s xs d out a) (g : consistent os s xs d other b)
    (i : Index (keys xs)) (v : Single i.val) (r : CreditMoneySeries.Report Unit)
    (m : State.live v r ∈ out i) (q : Question P) :
    ¬ (a i.val v.frame.time (r ()).due q ∧ ¬ b i.val v.frame.time (r ()).due q) := by
  rw [(unique _ _ _ d h g).2 i v r m]
  exact fun pair => pair.2 pair.1

end Obligations.Audit.FormationCase
