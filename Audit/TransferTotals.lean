import Audit.TransferTrace

namespace Obligations.Audit.TransferDelta
open CreditMoneyCatalog FormationTransfer
open Surety (Moment)
variable {P : Type} [DecidableEq P]

def sum (n : Nat) : List (Ticket P) → Nat
  | [] => 0
  | a::xs => units n a.part + sum n xs

def covers (n i : Nat) : Option Discharge.Extent → Prop
  | none => False
  | some .whole => i < n
  | some (.part p) => p.lo ≤ i ∧ i < p.hi

def apart : Option Discharge.Extent → Option Discharge.Extent → Bool
  | none,_ | _,none => true
  | some (.part p),some (.part q) => decide (p.hi ≤ q.lo ∨ q.hi ≤ p.lo)
  | _,_ => false

theorem disjoint (n i : Nat) (p q : Option Discharge.Extent) (h : apart p q = true) :
    ¬ (covers n i p ∧ covers n i q) := by
  cases p with
  | none => simp [covers]
  | some p =>
    cases q with
    | none => simp [covers]
    | some q => cases p <;> cases q <;> simp [apart,covers] at * <;> omega

def exclusive (xs : List (Ticket P)) :=
  xs.all fun a => xs.all fun c => decide (a = c) || apart a.part c.part

theorem noDouble (xs : List (Ticket P)) (h : exclusive xs = true)
    (a c : Ticket P) (ma : a ∈ xs) (mc : c ∈ xs) (n i : Nat)
    (ha : covers n i a.part) (hc : covers n i c.part) : a = c := by
  simp only [exclusive,List.all_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  exact (h a ma c mc).resolve_right (fun e => disjoint n i _ _ e ⟨ha,hc⟩)

def credited (b : Bundle P) (t : Moment) := sum b.link.origin.principal (visible b t)

def balance (b : Bundle P) (t : Moment) : Bool :=
  match book b.link t with
  | none => false
  | some f =>
    match f.atTime t with
    | .error _ => false
    | .ok a => decide (credited b t = a.byPerformance)

def balanced (b : Bundle P) (t : Moment) :=
  ∃ (f : Ledger P), ∃ a, book b.link t = some f ∧ f.atTime t = .ok a ∧
    credited b t = a.byPerformance

theorem balance_iff (b : Bundle P) (t : Moment) : balance b t = true ↔ balanced b t := by
  unfold balance balanced
  cases book b.link t with
  | none => simp
  | some f =>
    cases eq : f.atTime t with
    | error e => simp [eq]
    | ok a => simp [eq]

theorem sameAccount (l : Link P) (t : Moment) (f : Ledger P) (get : book l t = some f)
    (a : ClaimTransfer.Account String P f.claim.quantity) (result : f.atTime t = .ok a)
    (z : Split P) (readout : read l.origin l.terms t = some z) :
    z.discharged = a.discharged ∧ z.share = a.holderBalance ∧ z.retained = a.retained ∧
    z.holder = a.holder := by
  cases eq : l.terms.deal.atTime (right l.origin l.terms) l.terms.entries t t l.terms.limits with
  | error e => simp [book,eq,Except.toOption] at get
  | ok snap =>
    cases he : snap.file with
    | none => simp [book,eq,he,Except.toOption] at get
    | some g =>
      simp [book,eq,he,Except.toOption] at get
      obtain ⟨⟨amount,_⟩,rfl⟩ := get
      simp [FormationTransfer.read,eq,he,Except.toOption,amount,result] at readout
      subst z
      exact ⟨rfl,rfl,rfl,rfl⟩

theorem conservation (b : Bundle P) (t : Moment) (n : Nat) (z : Split P)
    (ok : balanced b t) (agree : agrees b.link.origin b.link.terms t n z) :
    ∃ (f : Ledger P), ∃ a, book b.link t = some f ∧ f.atTime t = .ok a ∧
      n = a.remaining ∧ n + credited b t + a.byIdentity = b.link.origin.principal ∧
      z.share + z.retained + credited b t + a.byIdentity = b.link.origin.principal := by
  obtain ⟨f,a,get,result,cash⟩ := ok
  obtain ⟨used,share,kept,_⟩ := sameAccount _ _ _ get _ result _ agree.1
  have split := agree.2.1
  have total := agree.2.2.1
  have within := a.withinRemaining
  have lim := a.identityWithin
  unfold ClaimTransfer.Account.holderBalance at share
  unfold ClaimTransfer.Account.byPerformance at cash
  exact ⟨f,a,get,result,by omega,by omega,by omega⟩

end Obligations.Audit.TransferDelta
