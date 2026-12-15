import Audit.TransferCertified
import Audit.AssignmentRiskConsistency

/-! Сарбаш, гл. IV § 11 п. 4, с. 237–238. Одно распоряжение охватывает
весь доступный остаток. Конкуренция не создаёт ещё одного долга. -/
namespace Obligations.Audit.TransferPriority
open ClaimTransfer Priority FormationTransfer TransferDelta
open Surety (Moment)
variable {P : Type} [DecidableEq P]
abbrev Title (P : Type) := Grant String P
abbrev Offer (P : Type) := Bargain.Book String P String
abbrev Standing (P : Type) := Bargain.Position String P String

structure Contest (P : Type) where
  bundle : Bundle P
  offers : List (Offer P)
  original : List (Wire P)
  evidence : List (DebtorFinding String P) := []
  facts : List (Knowledge String P) := []
  through : Moment

def race (c : Contest P) : Race String P String :=
  let l := c.bundle.link
  ⟨right l.origin l.terms,{l.terms.entries with payments := c.original},c.offers⟩

def leads (g : Title P) (gs : List (Title P)) :=
  0 < g.units ∧ ∀ x ∈ gs, x.deal ≠ g.deal ∧ g.time.before x.time = true ∧ x.units = 0

def earlier (g : Title P) (gs : List (Title P)) :=
  decide (0 < g.units) && gs.all (fun x =>
    decide (x.deal ≠ g.deal) && g.time.before x.time && decide (x.units = 0))

theorem earlier_iff (g : Title P) (gs : List (Title P)) :
    earlier g gs = true ↔ leads g gs := by
  simp [earlier,leads,List.all_eq_true,and_assoc]

theorem firstOnly (g : Title P) (gs : List (Title P)) (h : leads g gs)
    (x : Title P) (m : x ∈ g::gs) :
    (0 < x.units ↔ x = g) ∧ (x.time.before g.time = false) ∧
      (g.time.before x.time = false ↔ x = g) := by
  rcases List.mem_cons.mp m with rfl|later
  · simp [Moment.before,h.1]
  obtain ⟨_,lt,zero⟩ := h.2 x later
  have ne : x ≠ g := by intro e; subst x; simp [Moment.before] at lt
  have rev : x.time.before g.time = false := by simp [Moment.before] at lt ⊢; omega
  simp [ne,zero,lt,rev]

theorem independent (g k : Title P) (gs ks : List (Title P))
    (h : leads g gs) (j : leads k ks)
    (same : ∀ x, x ∈ g::gs ↔ x ∈ k::ks) : g = k :=
  ((firstOnly k ks j g ((same g).mp (.head _))).1).mp h.1

def ledgerRows (c : Contest P) (t : Moment) :=
  let r := (race c).right
  rowsThrough r.claim.id r.available t c.bundle.link.terms.entries.payments true

def agreesAt (c : Contest P) (t : Moment) (g : Title P) (s : Split P) (p : Standing P) :=
  let l := c.bundle.link
  g.deal = l.terms.deal.id ∧ g.recipient = l.terms.deal.assignee ∧
  s.passed = true ∧ s.holder = g.recipient ∧ s.retained = 0 ∧ s.share ≤ g.units ∧
  s.stage = .identified ((race c).right.kind l.terms.deal.agreed) g.time ∧
  p.right = l.origin.target.duty ∧ p.debtor = l.origin.target.debtor ∧ p.item = "RUB" ∧
  p.stage = s.stage ∧ p.finding.any Finding.passes = true ∧ p.holder = some g.recipient ∧
  p.original = 0 ∧ p.elsewhere = 0 ∧ p.assigned = s.share ∧ p.discharged = s.discharged ∧
  t.before g.time = false

def matchesAt (c : Contest P) (t : Moment) (g : Title P) (s : Split P) (p : Standing P) :=
  @decide (agreesAt c t g s p) (by unfold agreesAt; infer_instance)

theorem matches_iff (c : Contest P) (t : Moment) (g : Title P) (s : Split P) (p : Standing P) :
    matchesAt c t g s p = true ↔ agreesAt c t g s p := by
  simp only [matchesAt,decide_eq_true_eq]

def success {E A : Type} (x : Except E A) (f : A → Bool) := x.toOption.any f

theorem ok_iff {E A : Type} (x : Except E A) (f : A → Bool) :
    success x f = true ↔ ∃ a, x = .ok a ∧ f a = true := by
  cases x <;> simp [success,Except.toOption,Option.any]

theorem some_iff {A : Type} (x : Option A) (f : A → Bool) :
    x.any f = true ↔ ∃ a, x = some a ∧ f a = true := by
  cases x <;> simp [Option.any]

def testOrder (c : Contest P) (t : Moment) (s : Split P) (o : Order String P) :=
  let r := race c
  match o.first with
  | none => o.laterGrants.isEmpty && !s.passed && decide (s.holder = r.right.claim.creditor) &&
      success (ledgerRows c t) fun a =>
      success (rowsThrough r.right.claim.id r.right.available t c.original true) fun b => decide (a = b)
  | some g => earlier g o.laterGrants &&
      success (r.adjudicated t t c.evidence) fun actual => actual.any fun (a : Offer P) =>
      success (ledgerRows c t) fun ws =>
      success (r.positionAt t t c.evidence) fun pos => pos.any fun p =>
        decide (a.history.payments = ws) && matchesAt c t g s p

def inspectAt (c : Contest P) (t : Moment) :=
  (FormationTransfer.read c.bundle.link.origin c.bundle.link.terms t).any fun s =>
    success ((race c).atTime t t) (testOrder c t s)

def resolved (c : Contest P) (t : Moment) :=
  let r := race c
  ∃ s, FormationTransfer.read c.bundle.link.origin c.bundle.link.terms t = some s ∧
    ∃ o, r.atTime t t = .ok o ∧
    match o.first with
    | none => o.laterGrants = [] ∧ s.passed = false ∧ s.holder = r.right.claim.creditor ∧
      ∃ ws, ledgerRows c t = .ok ws ∧ rowsThrough r.right.claim.id r.right.available t c.original true = .ok ws
    | some g => leads g o.laterGrants ∧
       ∃ actual p, r.adjudicated t t c.evidence = .ok (some actual) ∧
         ledgerRows c t = .ok actual.history.payments ∧ r.positionAt t t c.evidence = .ok (some p) ∧
         agreesAt c t g s p

end Obligations.Audit.TransferPriority
