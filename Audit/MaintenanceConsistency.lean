import Obligations.MaintenancePayments
import Obligations.Consistency

namespace Obligations.Audit.MaintenanceConsistency
open MaintenancePayments MaintenanceIndexation PaymentAllocation PaymentComponents Consistency

structure History (P B L : Type) where
  award : Award P
  transfers : List (Transfer B L)

variable {P B L : Type} [DecidableEq B]

/-- Причитающееся содержание по одному периоду. Сначала покрываются
издержки получения исполнения, затем основной долг по содержанию. -/
def principal (a : Award P) (l : Ledger) (s : Side) (day : Nat) : Except MaintenancePayments.Issue Nat :=
  let p := a.period s
  if day < p.dueDay then .ok 0 else
    ((installmentAmount a.purpose a.initialAmount p.method p.amountByTerms p.rounding).mapError
      MaintenancePayments.Issue.indexation).map fun gross =>
        let paid := match s with | .first => l.credited.first | .second => l.credited.second
        gross - (paid - p.collectionCosts)

theorem principal_matches (a : Award P) (l : Ledger) (s : Side) (day : Nat) :
    (a.remaining l s day).map Debt.principal = principal a l s day := by
  by_cases early : day < (a.period s).dueDay
  · simp [Award.remaining,principal,early,Except.map,pure,Except.pure,bind,Except.bind]
  · cases h : installmentAmount a.purpose a.initialAmount (a.period s).method
        (a.period s).amountByTerms (a.period s).rounding <;>
      simp [Award.remaining,principal,early,h,Except.mapError,Except.map,pure,Except.pure,
        bind,Except.bind,statutoryPrincipal] <;> rfl

def bookedTotal (l : Ledger) := l.credited.total + l.unapplied

theorem booking_conserves (a : Award P) (before after : Ledger) (day amount : Nat)
    (designation : Direction Side) (posted : a.book before day amount designation = .ok after) :
    bookedTotal after = bookedTotal before + amount := by
  simp only [Award.book,bind,Except.bind,pure,Except.pure] at posted
  split at posted <;> try contradiction
  split at posted <;> try contradiction
  split at posted <;> try contradiction
  rename_i entry _
  cases posted
  have invariant := entry.accountedFor
  simp only [bookedTotal,Amounts.total] at invariant ⊢
  omega

def visibleAmount (t : Transfer B L) (day : Nat) : Nat :=
  if t.wire.performanceDay.any (· ≤ day) then t.amount else 0

private theorem post_conserves (a : Award P) (cut : Nat) (x y : Nat × Ledger) (t : Transfer B L)
    (posted : a.postTransfer cut x t = .ok y) :
    bookedTotal y.2 = bookedTotal x.2 + visibleAmount t cut := by
  obtain ⟨last,l⟩ := x
  cases hd : t.wire.performanceDay with
  | none => simp [Award.postTransfer,hd,pure,Except.pure] at posted; cases posted; simp [visibleAmount,Option.any,hd]
  | some day =>
    by_cases future : cut < day
    · simp [Award.postTransfer,hd,future,pure,Except.pure] at posted
      cases posted
      simp [visibleAmount,Option.any,hd,Nat.not_le_of_lt future]
    · cases h : a.book l day t.amount t.designation <;> by_cases late : day < last <;>
        simp [Award.postTransfer,hd,h,future,late,bind,Except.bind,pure,Except.pure] at posted
      cases posted
      simpa [visibleAmount,Option.any,hd,Nat.le_of_not_lt future] using booking_conserves _ _ _ _ _ _ h

private theorem fold_conserves (a : Award P) (cut : Nat) (ts : List (Transfer B L))
    (x y : Nat × Ledger) (posted : ts.foldlM (a.postTransfer cut) x = .ok y) :
    bookedTotal y.2 = bookedTotal x.2 + ts.foldr (fun t n => visibleAmount t cut + n) 0 := by
  induction ts generalizing x with
  | nil => cases posted; simp
  | cons t ts ih =>
    cases hs : a.postTransfer cut x t with
    | error err => simp [List.foldlM,hs,bind,Except.bind] at posted
    | ok z =>
      simp [List.foldlM,hs,bind,Except.bind] at posted
      rw [ih z posted,post_conserves a cut x z t hs]
      simp [Nat.add_assoc]

theorem ledger_conserves (h : History P B L) (cut : Nat) (l : Ledger)
    (posted : h.award.ledgerThrough h.transfers cut = .ok l) :
    bookedTotal l = h.transfers.foldr (fun t n => visibleAmount t cut + n) 0 := by
  unfold Award.ledgerThrough at posted
  cases hs : h.transfers.foldlM (h.award.postTransfer cut) (0, Ledger.mk ⟨0,0⟩ 0) with
  | error err => simp [hs,bind,Except.bind] at posted
  | ok z =>
    simp [hs,bind,Except.bind,pure,Except.pure] at posted
    subst l
    simpa [bookedTotal,Amounts.total] using fold_conserves _ _ _ _ _ hs

def due (h : History P B L) (day : Nat) (s : Side) : Except MaintenancePayments.Issue Nat := do
  let l ← h.award.ledgerThrough h.transfers day
  principal h.award l s day

inductive Finding (P : Type) where
  | amount (result : Except MaintenancePayments.Issue Nat)
  | claim (result : Except MaintenancePayments.Issue (Option (Obligation P Nat)))

structure Outcome (P : Type) where
  payer : P
  recipient : P
  balances : Side → Except MaintenancePayments.Issue Nat

def maintenance : Model (History P B L) Unit Unit Side (Finding P) (Outcome P) where
  admissible a := a.knownThrough.before a.cut = false
  possible a o := o.payer = a.history.award.payer ∧ o.recipient = a.history.award.recipient ∧
    ∀ s, o.balances s = due a.history a.cut.day s
  derives a _ s f :=
    let h := a.history
    match f with
    | .amount result => result = (do
        let l ← h.award.ledgerThrough h.transfers a.cut.day
        (h.award.remaining l s a.cut.day).map Debt.principal)
    | .claim result => result = h.award.claimAsOf h.transfers s a.cut.day
  satisfies o s f := match f with
    | .amount n => n = o.balances s
    | .claim c => c = (o.balances s).map (Money.paymentDuty o.payer o.recipient id)
  gap _ _ := False

theorem maintenance_realizable : JointlyRealizable (maintenance (P := P) (B := B) (L := L)) := by
  intro a _
  let h := a.history
  let day := a.cut.day
  refine ⟨⟨h.award.payer,h.award.recipient,due h day⟩,⟨rfl,rfl,fun _ => rfl⟩,?_⟩
  intro _ s f proof
  cases f with
  | amount n =>
    subst n
    simp [maintenance,due,h,day,principal_matches]
  | claim c =>
    subst c
    change h.award.claimAsOf _ s day = (due h day s).map _
    cases hl : h.award.ledgerThrough h.transfers day with
    | error err => simp [Award.claimAsOf,due,hl,Except.map,bind,Except.bind]
    | ok l =>
      have hm := principal_matches h.award l s day
      cases hd : h.award.remaining l s day <;>
        simp [Award.claimAsOf,due,hl,← hm,hd,Except.map,bind,Except.bind,pure,Except.pure]

theorem maintenance_compatible : Compatible (maintenance (P := P) (B := B) (L := L)) :=
  joint_implies_compatible _ maintenance_realizable

end Obligations.Audit.MaintenanceConsistency
