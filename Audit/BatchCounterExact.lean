import Audit.LedgerUnion

namespace Obligations.Audit.BatchCounterExact
open BatchCounterClosed BatchCounterSeries BatchCounterBands BatchCounterArchive BatchPayments
open BatchSetoffSeries (File Case)
open Discharge ConfirmedCoverage JournalDelta
open Subsidiary (Portion)
open BatchCounterDelta (observation)
variable {P Q R : Type} [DecidableEq P]
variable (f : File P Q R) (dir : Directory P) (a : Case P)
  (hs : List (Instruction P)) (vs : List (Posting P)) (day : Nat)

theorem unchecked (k : Debt P) (miss : k ∉ vs.map Posting.target) :
    slices k vs = [] ∧ charge k vs = 0 := by
  induction vs with
  | nil => exact ⟨rfl,rfl⟩
  | cons v vs ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at miss
    obtain ⟨e,z⟩ := ih miss.2
    simp [slices,charge,Ne.symm miss.1,e,z]

theorem corrections (face : Nat) (old final entries : List Portion)
    (eq : ∀ q, q ∈ final ↔ q ∈ old ∨ q ∈ entries) :
    other face old final entries = 0 ∧ BookGrowth.added face final old = 0 ∧
    JournalDelta.absent face old final entries = 0 := by
  have law (u : Nat) : hit final u = (hit old u || hit entries u) := by
    apply Bool.eq_iff_iff.mpr
    simp only [hit,List.any_eq_true,Bool.or_eq_true,eq]
    constructor
    · rintro ⟨p,h,yes⟩
      rcases h with m|m
      · exact .inl ⟨p,m,yes⟩
      exact .inr ⟨p,m,yes⟩
    rintro (⟨p,m,yes⟩|⟨p,m,yes⟩)
    · exact ⟨p,.inl m,yes⟩
    exact ⟨p,.inr m,yes⟩
  refine ⟨(otherZero ..).mpr (fun u _ h => by rw [law,Bool.or_eq_true] at h; exact h),?_,?_⟩
  · change tally face (fun u => hit old u && !hit final u) = 0
    rw [tallyZero]
    intro u _
    rw [law]
    cases hit old u <;> rfl
  · rw [JournalDelta.absent,tallyZero]
    intro u _
    rw [law]
    cases hit old u <;> cases hit entries u <;> rfl

def exactBook (b : Book String P) :=
  ∀ k d c₀ c₁ n₀ n₁,
    Plain d.case ⟨day,0⟩ →
    observation k d ⟨day,0⟩ ⟨day,0⟩ f.template.other c₀ n₀ →
    observation k d ⟨day,0⟩ ⟨day,0⟩ b c₁ n₁ →
    let face := d.case.schedule.units
    let old := closed c₀ ⟨day,0⟩ ⟨day,0⟩
    let final := closed c₁ ⟨day,0⟩ ⟨day,0⟩
    let entries := slices k vs
    (∀ p, p ∈ final ↔ p ∈ old ∨ p ∈ entries) ∧
    other face old final entries = 0 ∧ BookGrowth.added face final old = 0 ∧
    JournalDelta.absent face old final entries = 0 ∧
    n₁ + charge k vs = n₀ + priorOverlap face old entries ∧
    (n₁ + charge k vs = n₀ ↔ ∀ u, u < face → hit entries u = true → hit old u = false)

def matchesBook (b : Book String P) :=
  ∀ k d c₀ c₁, f.template.other.findDuty k = .ok d →
    f.template.other.history k ⟨day,0⟩ ⟨day,0⟩ = .ok c₀ →
    b.history k ⟨day,0⟩ ⟨day,0⟩ = .ok c₁ →
    ∀ p, p ∈ closed c₁ ⟨day,0⟩ ⟨day,0⟩ ↔ p ∈ closed c₀ ⟨day,0⟩ ⟨day,0⟩ ∨ p ∈ slices k vs

theorem fromHistory (ok : acceptable f vs) (b : Book String P)
    (matchAll : matchesBook f vs day b) : exactBook f vs day b := by
  intro k d c₀ c₁ n₀ n₁ plain before after
  dsimp only
  have eq := matchAll k d c₀ c₁ before.1 before.2.1 after.2.1
  obtain ⟨outside,lost,missing⟩ := corrections d.case.schedule.units _ _ _ eq
  have tags := BatchCounterOrder.tagged _ _ _ _ vs ok.1
  have valid : check d.case.schedule.units (slices k vs) = true := by
    by_cases mem : k ∈ vs.map Posting.target
    · have size : nominal f k = d.case.schedule.units := by simp [nominal,before.1,Except.toOption]
      rw [← size]
      exact ok.2 k mem
    rw [(unchecked vs k mem).1]
    rfl
  have bal := BatchCounterDelta.reconcile k d _ _ _ _ _ _ _ _ vs
    (by simp [Surety.Moment.before]) plain before after (fun p m => (eq p).mpr (.inl m)) tags valid
  dsimp only at bal
  rw [outside,missing,Nat.add_zero,Nat.add_zero] at bal
  refine ⟨eq,outside,lost,missing,bal,?_⟩
  rw [bal,(show ∀ x : Nat, n₀ + x = n₀ ↔ x = 0 by intro x; omega),priorOverlap,tallyZero]
  constructor
  · intro test u lt hitEntry
    have h := test u lt
    simpa only [hitEntry,Bool.true_and] using h
  intro test u lt
  cases h : hit (slices k vs) u with
  | false => rfl
  | true => rw [test u lt h]; rfl

theorem exact (t : follows f dir a [] 0 hs vs) (ok : acceptable f vs)
    (le : ∀ v ∈ vs, v.row.day ≤ day) :
    ∃ b, finalBook f dir hs = some b ∧ exactBook f vs day b := by
  obtain ⟨rs,done,dates,ps⟩ := archive f dir a [] 0 day hs vs t le
  rw [List.append_nil] at done
  refine ⟨addRows f.template.other rs,by simp [finalBook,done],?_⟩
  apply fromHistory f vs day ok
  intro k d c₀ c₁ found before after p
  exact LedgerUnion.union d k p day f.template.other rs vs dates (ps k) c₀ c₁ found before after

end Obligations.Audit.BatchCounterExact
