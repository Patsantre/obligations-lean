import Audit.BatchPaymentDomain

namespace Obligations.Audit.BatchTimeline
open Consistency Composition Discharge BatchPayments BatchSettlement
open Surety (Moment)

structure Event (P : Type) where
  stamp : Moment
  payment : Payment P

abbrev Ledger (P : Type) := Book String P
abbrev Notices (P : Type) := List (Setoff.Notice P)
variable {P : Type} [DecidableEq P]
variable (ns : Notices P) (b : Ledger P) (e : Event P) (r : Answer)

def entries (k : Debt P) : List Delay.Entry :=
  let n := applied e.payment r k
  if n = 0 then [] else [⟨e.stamp,n⟩]

def record (d : Duty String P) : Duty String P :=
  let s := d.case.schedule
  {d with case := {d.case with schedule := {s with paid := s.paid ++ entries e r d.target}}}

def write : Ledger P := {b with duties := b.duties.map (record e r)}

def snapshot : Option (Setoff.Result P) := (Setoff.evaluate b ns e.stamp).toOption

abbrev matchesPayment (l : Setoff.Result P) :=
  let state := opening e.stamp e.stamp l
  state e.payment.first = some (r.2 (.debt .first)) ∧
  state e.payment.second = some (r.2 (.debt .second))

def applyOne : Option Answer := do
  let l ← snapshot ns b e
  let answer ← post e.stamp (opening e.stamp e.stamp l) e.payment
  let updated ← snapshot ns (write b e answer) e
  if matchesPayment e answer updated then return answer else none

def accepted := ∃ l next, Setoff.evaluate b ns e.stamp = .ok l ∧
  step e.stamp e.stamp (opening e.stamp e.stamp l) e.payment r ∧
  Setoff.evaluate (write b e r) ns e.stamp = .ok next ∧ matchesPayment e r next

theorem apply_iff : applyOne ns b e = some r ↔ accepted ns b e r := by
  have clock : e.stamp.before e.stamp = false := by simp [Moment.before]
  unfold accepted
  simp only [← post_exact _ _ _ _ clock]
  cases a : Setoff.evaluate b ns e.stamp with
  | error => simp [applyOne,snapshot,a,Except.toOption]
  | ok l =>
    cases c : post e.stamp (opening e.stamp e.stamp l) e.payment with
    | none => simp [applyOne,snapshot,a,c,Except.toOption]
    | some ans =>
      by_cases eq : ans = r
      · subst ans
        cases z : Setoff.evaluate (write b e r) ns e.stamp <;>
          simp [applyOne,snapshot,a,c,z,Except.toOption]
      · cases z : Setoff.evaluate (write b e ans) ns e.stamp <;>
          simp [applyOne,snapshot,a,c,z,Except.toOption,eq]

def ordered (seen : Moment) : List (Event P) → Prop
  | [] => True
  | [h] => seen.before h.stamp = false
  | h :: g :: tail => h.stamp.before g.stamp = true ∧ ordered seen (g :: tail)

def updateBook : Ledger P → List (Event P) → List Answer → Ledger P
  | book,h :: tail,x :: rest => updateBook (write book h x) tail rest
  | book,_,_ => book

def replay (ns : Notices P) : Ledger P → List (Event P) → Option (List Answer)
  | _,[] => some []
  | book,h :: tail => do
    let x ← applyOne ns book h
    let rest ← replay ns (write book h x) tail
    return x :: rest

def path (ns : Notices P) : Ledger P → List (Event P) → List Answer → Prop
  | _,[],[] => True
  | book,h :: tail,x :: rest =>
    accepted ns book h x ∧ path ns (write book h x) tail rest
  | _,_,_ => False

theorem replay_iff (es : List (Event P)) (rs : List Answer) :
    replay ns b es = some rs ↔ path ns b es rs := by
  induction es generalizing b rs with
  | nil => cases rs <;> simp [replay,path]
  | cons h tail ih =>
    cases rs with
    | nil =>
      simp only [replay,path]
      cases applyOne ns b h with
      | none => simp
      | some x => cases replay ns (write b h x) tail <;> simp [*]
    | cons x rest =>
      rw [path,← apply_iff,← ih]
      cases a : applyOne ns b h with
      | none => simp [replay,a]
      | some y =>
        cases g : replay ns (write b h y) tail <;> simp [replay,a,g]
        all_goals first | intro eq; subst x; simp [g] | skip

def additions (k : Debt P) : List (Event P) → List Answer → List Delay.Entry
  | h :: tail,x :: rest => entries h x k ++ additions k tail rest
  | _,_ => []

theorem origin (es : List (Event P)) (rs : List Answer) (d : Duty String P)
    (mem : d ∈ (updateBook b es rs).duties) :
    ∃ old ∈ b.duties, d.target = old.target ∧
      d.case.schedule.paid = old.case.schedule.paid ++ additions old.target es rs := by
  induction es generalizing b rs with
  | nil => exact ⟨d,mem,rfl,by simp [additions]⟩
  | cons h tail ih =>
    cases rs with
    | nil => exact ⟨d,mem,rfl,by simp [additions]⟩
    | cons x rest =>
      obtain ⟨prior,found,same,paid⟩ := ih (write b h x) rest mem
      obtain ⟨old,m,rfl⟩ := List.mem_map.mp found
      refine ⟨old,m,same,?_⟩
      rw [paid,additions,← List.append_assoc]
      rfl

theorem payment_balance (valid : accepted ns b e r) :
    ∃ before after, Setoff.evaluate b ns e.stamp = .ok before ∧
      Setoff.evaluate (write b e r) ns e.stamp = .ok after ∧
      BatchWitness.common b ns e.stamp e.stamp before ∧
      BatchWitness.common (write b e r) ns e.stamp e.stamp after ∧
      ∀ k, k = e.payment.first ∨ k = e.payment.second →
        (opening e.stamp e.stamp after k).map (· + applied e.payment r k) =
          opening e.stamp e.stamp before k := by
  obtain ⟨l,m,run,ok,updated,matchRows⟩ := valid
  refine ⟨l,m,run,updated,BatchWitness.joint _ _ _ _ _ run,
    BatchWitness.joint _ _ _ _ _ updated,?_⟩
  intro k which
  have diff : e.payment.second ≠ e.payment.first :=
    fun h => e.payment.distinct (congrArg Target.contract h.symm)
  have same : opening e.stamp e.stamp m k =
      update (opening e.stamp e.stamp l) e.payment r k := by
    rcases which with rfl | rfl
    · simpa only [update,if_true] using matchRows.1
    · simpa only [update,if_neg diff,if_true] using matchRows.2
  rw [same]
  exact restore _ _ _ _ _ ok k

theorem at_index (es : List (Event P)) (rs : List Answer) (ok : path ns b es rs)
    (n : Nat) (item : es.get? n = some e) :
    ∃ x, rs.get? n = some x ∧ accepted ns (updateBook b (es.take n) (rs.take n)) e x := by
  induction es generalizing b rs n with
  | nil => simp at item
  | cons h tail ih =>
    cases rs with
    | nil => contradiction
    | cons x rest =>
      rw [path] at ok
      cases n with
      | zero =>
        cases Option.some.inj item
        exact ⟨x,rfl,ok.1⟩
      | succ n => exact ih _ _ ok.2 n item

end Obligations.Audit.BatchTimeline
