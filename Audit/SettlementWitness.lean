import Audit.RegistryWitness
import Audit.SettlementReview

namespace Obligations.Audit.SettlementWitness
open Consistency Composition SettlementPaths SettlementReview
variable (r : SettlementReview.Record) (debt cash : Nat) (a : Date)

def build (clock : a.knownThrough.before a.cut = false) :=
  RegistryWitness.solve keys a (uses (basis r) debt cash) ids (seed (basis r) debt cash a clock)

theorem present (ok : Valid (basis r) a) :
    (build r debt cash a ok.1).isSome = fits r debt := by
  unfold build
  rw [RegistryWitness.agrees]
  exact (search_exact r debt cash a ok).symm

theorem posted (ok : Valid (basis r) a) (data)
    (hit : build r debt cash a ok.1 = some data) :
    Witness (assessmentModel r cash (some debt)) a
      (RegistryWitness.output _ data openLedger) ∧
    ∀ k, data.report k = some (result debt cash k) ∧
      RegistryWitness.Source a (uses (basis r) debt cash) data k (result debt cash k) := by
  have cert := RegistryWitness.verified keys a (uses (basis r) debt cash) ids
    (seed _ _ _ _ ok.1) openLedger (by intro i; cases i <;> decide)
    (by intro k; cases k <;> decide) (valid _ _ _ _ ok) data hit
  have w := cert.1 openLedger (Valid (basis r))
  have eq := unique (basis r) debt cash a (PathWitness.complete openLedger data.report)
    ((RegistryModel.witness_iff _ (Valid (basis r)) a _).mp ⟨data.answers,w⟩)
  constructor
  · refine ⟨⟨w.1,?_,by intro h; contradiction⟩,w.2⟩
    exact congrFun eq .opening
  · intro k
    suffices h : data.report k = some (result debt cash k) from ⟨h,(cert.2 _ _).mp h⟩
    have read := congrFun eq k
    unfold PathWitness.complete at read
    cases e : data.report k with
    | none => rw [e] at read; cases k <;> contradiction
    | some v => rw [e] at read; exact congrArg some read

instance gapActive (i : Topic) : Decidable ((applications r cash none i).applies a) :=
  inferInstanceAs (Decidable (i = Topic.basis))

def gapSeed : ∀ i, RegistrySearch.Evidence (applications r cash none i) a := by
  intro i active h
  change i = .basis at active
  subst i
  change LocalVariants.fixed (basis r).number = true at h
  rw [(basis r).variableResult] at h
  contradiction

def gapBuild := RegistryWitness.solve keys a (applications r cash none) ids (gapSeed r cash a)

theorem gapValid (ok : Valid (basis r) a) (i) :
    LocalVariants.validUse (applications r cash none i) a := by
  intro active
  change i = .basis at active
  subst i
  exact valid (basis r) 0 cash a ok .basis trivial

theorem gapPresent (ok : Valid (basis r) a) (gap : missing r = true) :
    (gapBuild r cash a).isSome = true := by
  obtain ⟨o,⟨p,_,_⟩,rules⟩ := (open_iff r cash a ok).mpr gap a ok
  unfold gapBuild
  rw [RegistryWitness.agrees]
  exact (RegistrySearch.check_iff _ _ _ _ openLedger (by intro i; cases i <;> decide)
    (by intro k; cases k <;> decide) (gapValid r cash a ok) _ (Valid (basis r))).mpr
      ⟨o,p,rules⟩

theorem gapPosted (ok : Valid (basis r) a) (gap : missing r = true) (data)
    (hit : gapBuild r cash a = some data) :
    Witness (assessmentModel r cash none) a (RegistryWitness.output _ data openLedger) ∧
    data.report = openLine none ∧ data.answers .distribution = none ∧
    data.answers .discharge = none := by
  have cert := RegistryWitness.verified keys a (applications r cash none) ids
    (gapSeed r cash a) openLedger (by intro i; cases i <;> decide)
    (by intro k; cases k <;> decide) (gapValid r cash a ok) data hit
  have w := cert.1 openLedger (Valid (basis r))
  obtain ⟨x,hitX,wx,_⟩ := RegistryModel.projection _ _ _ _ w .basis rfl
  have unknown : (basis r).value x = none := by
    cases e : (basis r).value x with
    | none => rfl
    | some n => exact False.elim ((missing_iff r a ok).mp gap ⟨n,x,wx,e⟩)
  have line : data.report = openLine none := by
    funext k
    have exactLine (v) : data.report k = some v ↔ openLine none k = some v := by
      rw [cert.2,← congrArg openLine unknown]
      constructor
      · rintro ⟨i,y,active,hy,e⟩
        change i = .basis at active
        subst i
        change data.answers .basis = some x at hitX
        cases Option.some.inj (hitX.symm.trans hy)
        exact e
      · intro e; exact ⟨.basis,x,rfl,hitX,e⟩
    cases h : data.report k with
    | some v => exact ((exactLine v).mp h).symm
    | none =>
      cases e : openLine none k with
      | none => rfl
      | some v => rw [(exactLine v).mpr e] at h; contradiction
  have empty (k) : PathWitness.complete openLedger data.report k = none := by
    rw [line]; cases k <;> rfl
  exact ⟨⟨⟨w.1,empty .opening,fun _ => empty⟩,w.2⟩,line,
    (w.1 .distribution).2 (by intro h; contradiction),
    (w.1 .discharge).2 (by intro h; contradiction)⟩

def solve (n : Option Nat) : Option (RegistryWitness.Record (applications r cash n)) :=
  if h : eligible r a = true then
    match n with
    | some d => build r d cash a ((eligible_iff r a).mp h).1
    | none => if missing r then gapBuild r cash a else none
  else none

theorem exactSolve (n : Option Nat) :
    (solve r cash a n).isSome = true ↔ Valid (basis r) a ∧
      JointlyRealizable (assessmentModel r cash n) := by
  unfold solve
  split
  · rename_i h
    have ok := (eligible_iff r a).mp h
    rw [and_iff_right ok]
    cases n with
    | some d => rw [assessed_iff r d cash a ok,present r d cash a ok]
    | none =>
      rw [open_iff r cash a ok]
      split
      · rename_i g; exact iff_of_true (gapPresent r cash a ok g) g
      · rename_i g; exact iff_of_false (by intro h; contradiction) g
  · rename_i h
    exact iff_of_false (by intro h; contradiction) (fun p => h ((eligible_iff r a).mpr p.1))

theorem sound (n : Option Nat) (data) (hit : solve r cash a n = some data) :
    Witness (assessmentModel r cash n) a (RegistryWitness.output _ data openLedger) ∧
    data.report = match n with
      | none => openLine none
      | some d => fun k => some (result d cash k) := by
  have ok := ((exactSolve r cash a n).mp (by rw [hit]; rfl)).1
  unfold solve at hit
  rw [dif_pos ((eligible_iff r a).mpr ok)] at hit
  cases n with
  | some d =>
    have w := posted r d cash a ok data hit
    exact ⟨w.1,funext fun k => (w.2 k).1⟩
  | none =>
    cases g : missing r with
    | false => simp [g] at hit
    | true =>
      simp only [g,if_true] at hit
      have w := gapPosted r cash a ok g data hit
      exact ⟨w.1,w.2.1⟩

end Obligations.Audit.SettlementWitness
