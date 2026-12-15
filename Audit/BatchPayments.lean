import Audit.BatchIdentityFields
import Audit.PaymentDirectionConsistency

namespace Obligations.Audit.BatchPayments
open Consistency Composition Discharge PaymentAllocation PaymentDischargeConsistency
open PaymentDirectionConsistency (Facts posting_iff_witness)
open Surety (Moment)

abbrev Debt (P : Type) := Target String P
abbrev State (P : Type) := Debt P → Option Nat
abbrev Answer := Amounts × (Account → Nat)

/-- Вход реконструкции — уже полученные платежи по двум ценам в одной
валюте. Последовательность задана после зачётов на этом срезе. -/
structure Payment (P : Type) where
  first : Debt P
  second : Debt P
  distinct : first.contract ≠ second.contract
  payer : first.debtor = second.debtor
  payee : first.creditor = second.creditor
  facts : Facts
  cash : Nat

variable {P : Type} [DecidableEq P]
variable (cut known : Moment) (b : State P) (p : Payment P)

def assessment (x y : Nat) (k : Order) : Assessment PaymentConsistency.History Unit :=
  ⟨⟨⟨x,y⟩,p.cash,k⟩,cut,known,()⟩

def step (r : Answer) := ∃ x y k, b p.first = some x ∧ b p.second = some y ∧
  p.facts.order cut.day = .ok k ∧ Witness combined (assessment cut known p x y k) r

def post : Option Answer := do
  let x ← b p.first
  let y ← b p.second
  let d ← (p.facts.post cut.day ⟨x,y⟩ p.cash).toOption
  return (d.shares,fun
    | .debt .first => x - d.shares.first
    | .debt .second => y - d.shares.second
    | .unapplied => d.unapplied)

theorem post_exact (clock : known.before cut = false) (r : Answer) :
    post cut b p = some r ↔ step cut known b p r := by
  rcases r with ⟨s,out⟩
  cases a : b p.first with
  | none => simp [post,step,a]
  | some x =>
    cases c : b p.second with
    | none => simp [post,step,a,c]
    | some y =>
      have iff := posting_iff_witness (assessment cut known p x y (.only .first)) p.facts clock s out
      simp only [step,a,c,Option.some.injEq,exists_and_left,exists_eq_left']
      change _ ↔ ∃ k, p.facts.order cut.day = .ok k ∧ Witness combined (assessment cut known p x y k) (s,out)
      rw [← show _ ↔ ∃ k, p.facts.order cut.day = .ok k ∧
        Witness combined (assessment cut known p x y k) (s,out) from iff]
      simp only [assessment]
      cases h : p.facts.post cut.day ⟨x,y⟩ p.cash with
      | error => simp [post,a,c,h,Except.toOption]
      | ok d =>
        simp [post,a,c,h,Except.toOption]
        rintro rfl
        constructor
        · rintro rfl
          exact ⟨rfl,rfl,rfl⟩
        · rintro ⟨u,v,w⟩
          apply funext
          intro k
          cases k with
          | debt side => cases side; exact u.symm; exact v.symm
          | unapplied => exact w.symm

def update (r : Answer) : State P := fun t =>
  if t = p.first then some (r.2 (.debt .first))
  else if t = p.second then some (r.2 (.debt .second)) else b t

def run (cut : Moment) : State P → List (Payment P) → Option (List Answer)
  | _,[] => some []
  | state,h :: tail => do
    let r ← post cut state h
    let rest ← run cut (update state h r) tail
    return r :: rest

def trace (cut known : Moment) : State P → List (Payment P) → List Answer → Prop
  | _,[],[] => True
  | state,h :: tail,r :: rest =>
    step cut known state h r ∧ trace cut known (update state h r) tail rest
  | _,_,_ => False

theorem run_exact (clock : known.before cut = false) (ps : List (Payment P)) (rs : List Answer) :
    run cut b ps = some rs ↔ trace cut known b ps rs := by
  induction ps generalizing b rs with
  | nil => cases rs <;> simp [run,trace]
  | cons h tail ih =>
    cases rs with
    | nil =>
      simp only [run,trace]
      cases post cut b h with
      | none => simp
      | some r => cases run cut (update b h r) tail <;> simp [*]
    | cons r rest =>
      rw [trace,← post_exact cut known b h clock,← ih]
      cases e : post cut b h with
      | none => simp [run,e]
      | some t =>
        cases g : run cut (update b h t) tail <;> simp [run,e,g]
        all_goals first | intro eq; subst r; simp [g] | skip

def finish : State P → List (Payment P) → List Answer → State P
  | state,h :: tail,r :: rest => finish (update state h r) tail rest
  | state,_,_ => state

def applied (p : Payment P) (r : Answer) (k : Debt P) :=
  if k = p.first then r.1.first else if k = p.second then r.1.second else 0

def credited (k : Debt P) : List (Payment P) → List Answer → Nat
  | h :: tail,r :: rest => applied h r k + credited k tail rest
  | _,_ => 0

theorem restore (r : Answer) (ok : step cut known b p r) (k : Debt P) :
    (update b p r k).map (· + applied p r k) = b k := by
  obtain ⟨x,y,d,a,c,_,w⟩ := ok
  have one : r.2 (.debt .first) + r.1.first = x := w.1.2.2.1 .first
  have two : r.2 (.debt .second) + r.1.second = y := w.1.2.2.1 .second
  by_cases f : k = p.first
  · subst k
    simp [update,applied,a,one]
  by_cases g : k = p.second
  · subst k
    simp [update,applied,c,f,two]
  cases h : b k <;> simp [update,applied,f,g,h]

theorem conservation (ps : List (Payment P)) (rs : List Answer)
    (ok : trace cut known b ps rs) (k : Debt P) :
    (finish b ps rs k).map (· + credited k ps rs) = b k := by
  induction ps generalizing b rs with
  | nil => cases rs <;> cases h : b k <;> simp [finish,credited,h]
  | cons h tail ih =>
    cases rs with
    | nil => contradiction
    | cons r rest =>
      rw [trace] at ok
      rw [finish,credited,Nat.add_comm (applied ..)]
      have eq := congrArg (Option.map (· + applied h r k)) (ih _ _ ok.2)
      rw [restore cut known b h r ok.1 k] at eq
      cases z : finish (update b h r) tail rest k <;> simpa [z,Nat.add_assoc] using eq

def sum {X : Type} (f : X → Nat) : List X → Nat
  | [] => 0
  | h :: t => f h + sum f t

theorem cash (ps : List (Payment P)) (rs : List Answer) (ok : trace cut known b ps rs) :
    sum (fun r => r.1.total) rs + sum (fun r => r.2 .unapplied) rs = sum Payment.cash ps := by
  induction ps generalizing b rs with
  | nil => cases rs <;> simp_all [trace,sum]
  | cons h tail ih =>
    cases rs with
    | nil => contradiction
    | cons r rest =>
      rw [trace] at ok
      obtain ⟨_,_,_,_,_,_,w⟩ := ok.1
      have pay : r.2 .unapplied + r.1.total = h.cash := w.1.2.2.2
      have next := ih _ _ ok.2
      simp only [sum]
      omega

theorem at_index (ps : List (Payment P)) (rs : List Answer) (ok : trace cut known b ps rs)
    (n : Nat) (item : ps.get? n = some p) :
    ∃ r, rs.get? n = some r ∧ step cut known (finish b (ps.take n) (rs.take n)) p r := by
  induction ps generalizing b rs n with
  | nil => simp at item
  | cons h tail ih =>
    cases rs with
    | nil => contradiction
    | cons r rest =>
      rw [trace] at ok
      cases n with
      | zero =>
        cases Option.some.inj item
        exact ⟨r,rfl,ok.1⟩
      | succ n => exact ih _ _ ok.2 n item

theorem registered :
    Paragraphs.Specializes PaymentConsistency.distribution
      (Paragraphs.entry ⟨.performance,14⟩).statement ∧
    Paragraphs.Specializes settlement (Paragraphs.entry ⟨.termination,1⟩).statement :=
  ⟨.direct,.direct⟩

end Obligations.Audit.BatchPayments
