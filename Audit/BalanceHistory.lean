import Audit.RegistryArchive
import Audit.SettlementBook
import Audit.DatedObservations

namespace Obligations.Audit.BalanceHistory
open Consistency Composition SettlementPaths SettlementReview SettlementSeries
open Surety (Moment)
open DocumentArchive (batch visible)
open SettlementBook (exactLedger allowed)

variable {I : Type} [DecidableEq I]
abbrev File (I : Type) := List (DocumentArchive.Line I)

def amount (xs : File I) (i : I) := MultipleSum xs i
where
  MultipleSum : File I → I → Nat
    | [],_ => 0
    | x :: rest,j => (if x.claim.purpose = j then x.receipt.cash else 0) + MultipleSum rest j

def cash (xs : File I) (i : I) (t : Moment) := amount (batch xs t) i

/-- Ровно документы из полуоткрытого интервала (s,t]. -/
def between (xs : File I) (i : I) (s t : Moment) :=
  amount ((batch xs t).filter fun d => s.before d.claim.atTime) i

theorem partition (xs : File I) (i : I) (s : Moment) :
    amount (visible xs s) i + amount (xs.filter fun d => s.before d.claim.atTime) i =
      amount xs i := by
  induction xs with
  | nil => rfl
  | cons d xs ih =>
    unfold amount visible at *
    cases h : s.before d.claim.atTime <;>
      simp only [List.filter,h,Bool.not_true,Bool.not_false,Bool.false_eq_true,
        if_false,if_true,amount.MultipleSum] <;> omega

variable (old : List Receipt) (xs : File I)

theorem splitCash (i : I) (s t : Moment) (valid : DocumentArchive.Valid old xs t)
    (le : t.before s = false) :
    cash xs i s + between xs i s t = cash xs i t := by
  unfold cash between
  rw [← DocumentArchive.snapshot _ _ _ valid s le]
  exact partition ..

def onDate (a : Date) (t : Moment) : Date := {a with cut := t}

def Transition (a : Date) (additional : Nat) (prior next : Ledger) :=
  match prior .closing with
  | none => prior = openLedger ∧ next = openLedger
  | some left =>
    let credit := min additional left
    Witness PaymentConsistency.distribution (pay left a credit) (shares left additional) ∧
    Witness PaymentDischargeConsistency.settlement (pay left a additional) (settled left additional) ∧
    next .opening = prior .opening ∧
    next .credited = (prior .credited).map (· + credit) ∧
    next .closing = some (left - credit) ∧
    next .excess = (prior .excess).map (· + (additional - credit))

theorem transition (a : Date) (clock : a.knownThrough.before a.cut = false)
    (n : Option Nat) (before delta : Nat) :
    Transition a delta (ledger n before) (ledger n (before + delta)) := by
  cases n with
  | none => exact ⟨rfl,rfl⟩
  | some d =>
    obtain ⟨w,v,c,l,x⟩ := step a clock (some d) before delta
    exact ⟨w,v,rfl,congrArg some c,congrArg some l,congrArg some x⟩

variable (rs : I → SettlementReview.Record) (n : I → Option Nat)

def schedule (i : I) (t : Moment) := ledger (n i) (cash xs i t)

def Valid (a : Date) := a.knownThrough.before a.cut = false ∧ DocumentArchive.Valid old xs a.cut ∧
  ∀ i t, a.cut.before t = false → SettlementPaths.Valid (basis (rs i)) (onDate a t)

def Linked (a : Date) (o : I → Moment → Ledger) :=
  ∀ i s t, a.cut.before t = false → t.before s = false →
    Transition (onDate a t) (between xs i s t) (o i s) (o i t)

theorem linked (a : Date) (ok : Valid old xs rs a) : Linked xs a (schedule xs n) := by
  intro i s t past le
  have split := splitCash old xs i s t (DocumentArchive.prior _ _ _ ok.2.1 t past) le
  unfold schedule
  rw [← split]
  exact transition _ (ok.2.2 i t past).1 _ _ _

abbrev Results := (i : I) → (t : Moment) →
  RegistryModel.Result (applications (rs i) (cash xs i t) (n i))

def parts (key : I × Moment) : Family.Part Unit Unit (Results xs rs n) :=
  let i := key.1
  let t := key.2
  let m := assessmentModel (rs i) (cash xs i t) (n i)
  {Family.part m Projection.identity (fun o => o i t) with
    applies := fun a => a.cut.before t = false
    localModel := {m with
      admissible := fun a => m.admissible (onDate a t)
      possible := fun a => m.possible (onDate a t)
      derives := fun a => m.derives (onDate a t)
      gap := fun a => m.gap (onDate a t)}}

def Stable (a : Date) (o : Results xs rs n) :=
  ∀ i s t, a.cut.before s = false → a.cut.before t = false →
    original (rs i) (cash xs i s) (n i) (o i s) =
      original (rs i) (cash xs i t) (n i) (o i t)

def model := Family.model (parts xs rs n) (Valid old xs rs)
  (fun a o => Linked xs a (fun i t => (o i t).1) ∧ Stable xs rs n a o)

theorem atEarlier (r : SettlementReview.Record) (a : Date)
    (ok : SettlementPaths.Valid (basis r) a) (t : Moment) (le : a.cut.before t = false) :
    SettlementPaths.Valid (basis r) (onDate a t) := by
  have clock := DatedObservations.le_trans le ok.1
  have eligibleNow := (eligible_iff r a).mpr ok
  apply (eligible_iff ..).mp
  unfold eligible at *
  simp only [onDate,clock,ok.1] at *
  exact eligibleNow

def BasisWitness (r : SettlementReview.Record) (a : Date) (x : Answer r) :=
  let b := basis r
  Witness (Paragraphs.instanceAt b.number b.args).model (atCut b a) x

theorem unchanged (r : SettlementReview.Record) (a t : Date) (x : Answer r)
    (w : BasisWitness r a x) : BasisWitness r t x := by
  cases r <;> exact w

theorem chosen (r : SettlementReview.Record) (a : Date) (v : Option Nat)
    (ok : SettlementPaths.Valid (basis r) a) (h : allowed r v = true) :
    ∃ x, BasisWitness r a x ∧ (basis r).value x = v := by
  cases v with
  | none =>
    obtain ⟨x,w,gap,_⟩ := before_payment r a ok
    exact ⟨x,w,gap.mpr h⟩
  | some d => exact (fits_iff _ _ _ ok).mp h

variable (a : Date)

theorem localResult (o : Results xs rs n)
    (w : Witness (model old xs rs n) a o) (i : I) (t : Moment) (past : a.cut.before t = false) :
    Witness (assessmentModel (rs i) (cash xs i t) (n i)) (onDate a t) (o i t) :=
  ((Family.witness_iff ..).mp w).2 (i,t) past

theorem determined (o : Results xs rs n)
    (w : Witness (model old xs rs n) a o) (i : I) (t : Moment) (past : a.cut.before t = false) :
    (o i t).1 = schedule xs n i t :=
  exactLedger _ _ _ _ _ (localResult old xs rs n a o w i t past)

theorem build (ok : Valid old xs rs a) (x : ∀ i, Answer (rs i))
    (valid : ∀ i, BasisWitness (rs i) a (x i)) (agree : ∀ i, (basis (rs i)).value (x i) = n i) :
    ∃ o, Witness (model old xs rs n) a o ∧
      ∀ i t, a.cut.before t = false →
        original (rs i) (cash xs i t) (n i) (o i t) = some (x i) := by
  have each (i : I) (t : Moment) : ∃ out, a.cut.before t = false →
      Witness (assessmentModel (rs i) (cash xs i t) (n i)) (onDate a t) out ∧
      original (rs i) (cash xs i t) (n i) out = some (x i) ∧ out.1 = schedule xs n i t := by
    by_cases past : a.cut.before t = false
    · obtain ⟨o,w,kept,_⟩ := preserve_basis (rs i) (cash xs i t) (onDate a t) (n i)
        (ok.2.2 i t past) (x i) (unchanged _ _ _ _ (valid i)) (agree i)
      exact ⟨o,fun _ => ⟨w,kept,exactLedger _ _ _ _ _ w⟩⟩
    · exact ⟨(openLedger,fun _ => none),fun h => False.elim (past h)⟩
  let o : Results xs rs n := fun i t => (each i t).choose
  have spec (i : I) (t) (past : a.cut.before t = false) :
      Witness (assessmentModel (rs i) (cash xs i t) (n i)) (onDate a t) (o i t) ∧
      original (rs i) (cash xs i t) (n i) (o i t) = some (x i) ∧ (o i t).1 = schedule xs n i t :=
    (each i t).choose_spec past
  refine ⟨o,(Family.witness_iff ..).mpr ⟨⟨?_,?_⟩,fun p h => (spec p.1 p.2 h).1⟩,
    fun i t h => (spec i t h).2.1⟩
  · intro i s t past le
    have earlier := DatedObservations.le_trans le past
    change Transition _ _ (o i s).1 (o i t).1
    rw [(spec i s earlier).2.2,(spec i t past).2.2]
    exact linked old xs rs n a ok i s t past le
  · intro i s t hs ht
    exact (spec i s hs).2.1.trans (spec i t ht).2.1.symm

theorem exact (ok : Valid old xs rs a) :
    (∃ o, Witness (model old xs rs n) a o) ↔ ∀ i, allowed (rs i) (n i) = true := by
  constructor
  · rintro ⟨o,w⟩ i
    have le : a.cut.before a.cut = false := by simp [Surety.Moment.before]
    exact (SettlementBook.one _ _ _ _ (ok.2.2 i a.cut le)).mpr
      ⟨_,localResult old xs rs n a o w i _ le⟩
  · intro test
    have le : a.cut.before a.cut = false := by simp [Surety.Moment.before]
    obtain ⟨x,h⟩ := Classical.axiomOfChoice fun i =>
      chosen (rs i) a (n i) (ok.2.2 i a.cut le) (test i)
    obtain ⟨o,w,_⟩ := build old xs rs n a ok x (fun i => (h i).1) (fun i => (h i).2)
    exact ⟨o,w⟩

theorem uniformHistory (base : ∀ i, SettlementPaths.Valid (basis (rs i)) a) :
    ∃ choice : I → Option Nat, (∀ i, choice i = none ↔ missing (rs i) = true) ∧
      ∀ prior archive, JointlyRealizable (model prior archive rs choice) := by
  obtain ⟨choice,h⟩ := Classical.axiomOfChoice fun i => uniform (rs i) 0 a (base i)
  refine ⟨choice,fun i => (h i).2,?_⟩
  intro prior archive t ok
  exact (exact prior archive rs choice t ok).mpr
    (fun i => (SettlementBook.one _ _ 0 _ (base i)).mpr ((h i).1 a (base i)))

def check (is : List I) :=
  !a.knownThrough.before a.cut && DocumentArchive.check old xs a.cut &&
    is.all fun i => eligible (rs i) a && allowed (rs i) (n i)

theorem check_iff (is : List I) (cover : ∀ i, i ∈ is) :
    check old xs rs n a is = true ↔ Valid old xs rs a ∧ ∃ o, Witness (model old xs rs n) a o := by
  have neg (b : Bool) : (!b) = true ↔ b = false := by cases b <;> decide
  simp only [check,Bool.and_eq_true,neg,DocumentArchive.check_iff,List.all_eq_true,eligible_iff]
  constructor
  · rintro ⟨⟨clock,docs⟩,test⟩
    have ok : Valid old xs rs a :=
      ⟨clock,docs,fun i => atEarlier (rs i) a (test i (cover i)).1⟩
    exact ⟨ok,(exact old xs rs n a ok).mpr fun i => (test i (cover i)).2⟩
  · rintro ⟨ok,w⟩
    exact ⟨⟨ok.1,ok.2.1⟩,fun i _ =>
      ⟨ok.2.2 i a.cut (by simp [Moment.before]),(exact old xs rs n a ok).mp w i⟩⟩

end Obligations.Audit.BalanceHistory
