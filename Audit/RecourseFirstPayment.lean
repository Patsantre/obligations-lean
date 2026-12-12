import Audit.SolidaryPaymentHistory
import Audit.DatedObservations

namespace Obligations.Audit.RecourseFirstPayment
open Consistency PluralObligation Recourse SolidaryPaymentHistory
open Surety (Moment)

variable (h : SolidaryPaymentHistory.History P n face)

/-- На проверяемом срезе дата полного расчёта пока неизвестна.
Каждую дату проверяем как кандидата по проводкам до этой даты. -/
def atCut (cut known : Moment) : Assessment (SolidaryPaymentHistory.History P n face) Unit :=
  ⟨{h with paymentDay := cut},cut,known,()⟩

def ready (cut : Moment) :=
  let b := PluralConsistency.ledger (outside h) cut
  decide (b.remaining = 0 ∧ b.attributed h.payer = face)

def firstPayment (known : Moment) :=
  DatedObservations.firstFailure (h.events.map Prod.fst) known (fun cut => !ready h cut)

theorem ready_exact (cut known : Moment) (clock : known.before cut = false)
    (grounds : PluralConsistency.applicable h.grounds) :
    ready h cut = true ↔ ∃ o, Composition.Witness pairModel (atCut h cut known) o := by
  have self : cut.before cut = false := by simp [Surety.Moment.before]
  have ok : pairModel.admissible (atCut h cut known) := ⟨⟨clock,grounds⟩,clock,self⟩
  rw [witness_iff_paid _ ok]
  simp [ready,atCut,outside]

private theorem filter_same {α : Type} (rows : List α) (a b : α → Bool)
    (equal : ∀ x ∈ rows, a x = b x) : rows.filter a = rows.filter b := by
  induction rows with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filter,equal x (.head _),ih (fun y hy => equal y (.tail _ hy))]

private theorem stable (a b : Moment)
    (eq : ∀ t ∈ h.events.map Prod.fst, a.before t = b.before t) : ready h a = ready h b := by
  have rows := filter_same h.events (fun x => !a.before x.1) (fun x => !b.before x.1)
    (fun x mem => congrArg Bool.not (eq _ (List.mem_map_of_mem _ mem)))
  simp only [ready,PluralConsistency.ledger,PluralConsistency.eventsAt,outside,rows]

theorem first_exact (known : Moment) (grounds : PluralConsistency.applicable h.grounds) :
    let possible := fun cut => ∃ o, Composition.Witness pairModel (atCut h cut known) o
    match firstPayment h known with
    | none => ∀ cut, known.before cut = false → ¬ possible cut
    | some t => known.before t = false ∧ possible t ∧
        ∀ cut, known.before cut = false → possible cut → cut.before t = false := by
  dsimp only
  have check := DatedObservations.firstFailure_spec (h.events.map Prod.fst) known (fun t => !ready h t)
    (fun a b same => by dsimp only; rw [stable h a b same])
  cases found : firstPayment h known with
  | none =>
    change DatedObservations.firstFailure _ _ _ = none at found
    rw [found] at check
    intro cut clock w
    have r := (ready_exact h cut known clock grounds).mpr w
    simpa [r] using check cut clock
  | some t =>
    change DatedObservations.firstFailure _ _ _ = some t at found
    rw [found] at check
    obtain ⟨_,clock,yes,minimal⟩ := check
    refine ⟨clock,(ready_exact h t known clock grounds).mp (by simpa using yes),?_⟩
    intro cut inside w
    exact minimal cut inside (by simp [(ready_exact h cut known inside grounds).mpr w])

def chronological : List (Moment × α) → Prop
  | [] => True
  | r :: rs => (∀ v ∈ rs, v.1.before r.1 = false) ∧ chronological rs

private theorem visible_prefix (rs : List (Moment × α)) (a b : Moment) (ordered : chronological rs)
    (time : b.before a = false) :
    ∃ tail, rs.filter (fun r => !b.before r.1) = rs.filter (fun r => !a.before r.1) ++ tail := by
  induction rs with
  | nil => exact ⟨[],rfl⟩
  | cons r rs ih =>
    cases early : a.before r.1 with
    | false =>
      have late : b.before r.1 = false := by simp [Moment.before] at early time ⊢; omega
      obtain ⟨tail,eq⟩ := ih ordered.2
      exact ⟨tail,by simp [List.filter,early,late,eq]⟩
    | true =>
      have empty : rs.filter (fun v => !a.before v.1) = [] := by
        cases eq : rs.filter (fun v => !a.before v.1) with
        | nil => rfl
        | cons v rest =>
          have mem : v ∈ rs.filter (fun v => !a.before v.1) := eq ▸ List.Mem.head _
          obtain ⟨inRows,vis⟩ := List.mem_filter.mp mem
          have later := ordered.1 v inRows
          simp [Moment.before] at early vis later
          omega
      exact ⟨(r :: rs).filter (fun v => !b.before v.1),by simp [List.filter,early,empty]⟩

private theorem exhausted (b : External n face) (rows : List (Account.ExternalEvent n))
    (i : Fin n) (zero : b.remaining = 0) :
    (rows.foldl Account.afterEvent b).remaining = 0 ∧
      (rows.foldl Account.afterEvent b).attributed i = b.attributed i := by
  induction rows generalizing b with
  | nil => exact ⟨zero,rfl⟩
  | cons event rest ih =>
    cases event with
    | demand | judgment => exact ih b zero
    | satisfied j v =>
      have cap : b.creditable j v = 0 := by simp [Account.creditable,Account.claimAmount,zero]
      have conserved := b.conserved j v
      rw [cap,zero,Nat.add_zero] at conserved
      obtain ⟨bal,attr⟩ := ih (b.post j v) conserved
      exact ⟨bal,attr.trans (by simp [Account.post,Account.attributed,cap])⟩

theorem persists (ordered : chronological h.events) (a b : Moment) (time : b.before a = false)
    (full : ready h a = true) : ready h b = true := by
  obtain ⟨tail,eq⟩ := visible_prefix h.events a b ordered time
  simp only [ready,decide_eq_true_eq] at full ⊢
  let opening := PluralConsistency.ledger (outside h) a
  have split : PluralConsistency.ledger (outside h) b =
      (tail.map Prod.snd).foldl Account.afterEvent opening := by
    simp [opening,PluralConsistency.ledger,PluralConsistency.eventsAt,outside,eq,List.foldl_append]
  obtain ⟨zero,paid⟩ := exhausted opening (tail.map Prod.snd) h.payer full.1
  rw [split]
  exact ⟨zero,paid.trans full.2⟩

theorem since_first (known first cut : Moment) (grounds : PluralConsistency.applicable h.grounds)
    (ordered : chronological h.events) (found : firstPayment h known = some first)
    (inside : known.before cut = false) :
    (∃ o, Composition.Witness pairModel (atCut h cut known) o) ↔ cut.before first = false := by
  have spec := first_exact h known grounds
  rw [found] at spec
  refine ⟨spec.2.2 cut inside,fun time => (ready_exact h cut known inside grounds).mp ?_⟩
  exact persists h ordered first cut time ((ready_exact h first known spec.1 grounds).mpr spec.2.1)

private def exampleHistory (lastPayer : Fin 2) : SolidaryPaymentHistory.History Nat 2 100 := {
  parties := ⟨by decide,Fin.val,fun _ _ => Fin.ext,2,fun i => Nat.ne_of_lt i.isLt⟩
  shares := Division.equal 2 50
  payer := 0
  paymentDay := ⟨0,0⟩
  recovery := .ordinary
  reimbursed := fun _ => 0
  multiple := by decide
  grounds := {solidarityByLawOrContract := true}
  events := [(⟨1,0⟩,.judgment 0 100),(⟨2,0⟩,.satisfied 0 70),(⟨3,1⟩,.satisfied lastPayer 30),
    (⟨3,2⟩,.satisfied 1 15)]
  facts := fun _ => ⟨True,False,False⟩
  commonDefence := False }

example : firstPayment (exampleHistory 0) ⟨3,0⟩ = none ∧
    firstPayment (exampleHistory 0) ⟨3,2⟩ = some ⟨3,1⟩ ∧
    firstPayment (exampleHistory 1) ⟨3,2⟩ = none ∧
    (PluralConsistency.ledger (outside (exampleHistory 1)) ⟨3,2⟩).remaining = 0 :=
  ⟨rfl,rfl,rfl,rfl⟩

end Obligations.Audit.RecourseFirstPayment
