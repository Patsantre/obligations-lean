import Audit.RevisedChoices

namespace Obligations.Audit.RevisedBalances
open Consistency Composition SettlementPaths SettlementSeries SettlementReview
open SettlementBook (allowed exactLedger)
open BalanceHistory (BasisWitness Transition)
open PaymentKnowledge (Archive paid extra later inside)
open Surety (Moment)
variable {I : Type} [DecidableEq I]
variable {A : Type} (event : A → Moment) (docs : RegistryEvidence.File A)
  (read : I → RegistryEvidence.File A → BasisRecord) (interpretation : Penalty.MinimumUnitReading)

open DatedObservations (origin representative le_trans)
open RegistryEvidence (slice)

def records (i : I) (s : Date) :=
  SettlementReadings.under interpretation (read i (slice event docs s.cut s.knownThrough))

def stamps := docs.map (fun d => event d.body) ++ docs.map RegistryEvidence.Notice.received

def grid := DatedObservations.origin :: stamps event docs

def point (x y : Moment) : Date := ⟨(),x,y,()⟩

theorem same (s t : Date)
    (cut : ∀ x ∈ stamps event docs, s.cut.before x = t.cut.before x)
    (known : ∀ x ∈ stamps event docs, s.knownThrough.before x = t.knownThrough.before x) :
    slice event docs s.cut s.knownThrough = slice event docs t.cut t.knownThrough := by
  have one (d) (m : d ∈ docs) :
      RegistryEvidence.visible event s.cut s.knownThrough d =
        RegistryEvidence.visible event t.cut t.knownThrough d := by
    unfold RegistryEvidence.visible
    rw [cut _ (List.mem_append_of_mem_left _ (List.mem_map.mpr ⟨d,m,rfl⟩)),
        known _ (List.mem_append_of_mem_right _ (List.mem_map.mpr ⟨d,m,rfl⟩))]
  clear cut known
  unfold slice
  induction docs with
  | nil => rfl
  | cons d docs ih =>
    rw [List.filter,List.filter,one d (.head _),ih (fun x m => one x (.tail _ m))]

theorem sample (a s : Date) (past : inside a s) :
    ∃ x ∈ grid event docs, ∃ y ∈ grid event docs, inside a (point x y) ∧
      slice event docs x y = slice event docs s.cut s.knownThrough := by
  obtain ⟨x,m,xs,cut⟩ := representative (stamps event docs) s.cut
  obtain ⟨y,n,ys,known⟩ := representative (stamps event docs) s.knownThrough
  have order : y.before x = false := by
    rcases List.mem_cons.mp m with h|h
    · rw [h]; simp [DatedObservations.origin,Moment.before]
    exact (known x h).trans (le_trans xs past.2)
  exact ⟨x,m,y,n,⟨⟨le_trans xs past.1.1,le_trans ys past.1.2⟩,order⟩,
    same event docs (point x y) s cut known⟩

theorem hidden (d : RegistryEvidence.Notice A) (s : Date)
    (late : s.cut.before (event d.body) = true ∨ s.knownThrough.before d.received = true) (i : I) :
    records event (d :: docs) read interpretation i s = records event docs read interpretation i s := by
  unfold records
  rw [RegistryEvidence.hidden _ _ _ _ _ late]

def within (a : Date) (x y : Moment) :=
  !a.cut.before x && !a.knownThrough.before y && !y.before x

theorem within_iff (a : Date) (x y : Moment) :
    within a x y = true ↔ inside a (point x y) := by
  simp only [within,Bool.and_eq_true,Bool.not_eq_true',inside,later,point]

def allDates (a : Date) (test : RegistryEvidence.File A → Bool) :=
  (grid event docs).all fun x => (grid event docs).all fun y =>
    !(within a x y) || test (slice event docs x y)

theorem allDates_iff (a : Date) (test : RegistryEvidence.File A → Bool) :
    allDates event docs a test = true ↔
      ∀ s, inside a s → test (slice event docs s.cut s.knownThrough) = true := by
  rw [allDates,List.all_eq_true]
  constructor
  · intro rows s h
    obtain ⟨x,m,y,n,ok,eq⟩ := sample event docs a s h
    have answer := List.all_eq_true.mp (rows x m) y n
    simpa [(within_iff ..).mpr ok,eq] using answer
  intro valid x _
  apply List.all_eq_true.mpr
  intro y _
  cases h : within a x y with
  | false => rfl
  | true => exact valid (point x y) ((within_iff ..).mp h)

end Obligations.Audit.RevisedBalances
