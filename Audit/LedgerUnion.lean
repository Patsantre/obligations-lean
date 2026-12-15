import Audit.LedgerPacts
import Audit.BatchCounterBalance

namespace Obligations.Audit.LedgerUnion
open LedgerPacts LedgerInsert LedgerRow Discharge ConfirmedCoverage
open BatchCounterClosed BatchCounterArchive BatchCounterSeries BatchCounterBands BatchPayments
open Surety (Moment)
open Subsidiary (Portion)
variable {P : Type} [DecidableEq P]
variable (d : Duty String P) (k : Debt P) (t : Moment) (q : Portion)

theorem origin (b : Book String P) (c : Delay.Case String P)
    (found : b.findDuty k = .ok d) (read : b.history k t t = .ok c) :
    q ∈ closed c t t ↔ explains d k t q b := by
  have ref : c.schedule.ref = d.case.schedule.ref := by
    rw [(b.history_preserves_facts k d t t c found read).2]
  rw [← LedgerPacts.history d k t q b c found read,member]
  simp [Delay.Case.confirmedAt,Delay.Side.reached,recorded,ref,and_assoc]

theorem listed (b : Book String P) (x : Discharge.Record String P) :
    x ∈ selected k t b ↔ x ∈ b.records ∧ x.target = k ∧ t.before x.when = false := by
  rw [selected,PublicActRegister.erase_members,List.mem_filter]
  simp

theorem insertedOnly (b : Book String P) (rs : Records P) :
    explains d k t q (addRows b rs) ↔ explains d k t q b ∨
      ∃ x ∈ rs, x.target = k ∧ t.before x.when = false ∧ effect d k t q b x := by
  unfold explains
  constructor
  · rintro (old|⟨x,m,h⟩|pact)
    · exact .inl (.inl old)
    · obtain ⟨entry,who,date⟩ := (listed ..).mp m
      rcases (ChoiceLossBook.mem_append ..).mp entry with new|old
      · exact .inr ⟨x,new,who,date,h⟩
      exact .inl (.inr (.inl ⟨x,(listed ..).mpr ⟨old,who,date⟩,h⟩))
    exact .inl (.inr (.inr pact))
  · rintro ((old|⟨x,m,h⟩|pact)|⟨x,m,who,date,h⟩)
    · exact .inl old
    · obtain ⟨entry,who,date⟩ := (listed ..).mp m
      exact .inr (.inl ⟨x,(listed ..).mpr ⟨(ChoiceLossBook.mem_append ..).mpr (.inr entry),who,date⟩,h⟩)
    · exact .inr (.inr pact)
    exact .inr (.inl ⟨x,(listed ..).mpr ⟨(ChoiceLossBook.mem_append ..).mpr (.inl m),who,date⟩,h⟩)

theorem union (day : Nat) (b : Book String P) (rs : Records P) (vs : List (Posting P))
    (dates : dated day rs) (eq : parts k rs = ((slices k vs).map Extent.part).reverse)
    (c₀ c₁ : Delay.Case String P)
    (found : b.findDuty k = .ok d)
    (before : b.history k ⟨day,0⟩ ⟨day,0⟩ = .ok c₀)
    (after : (addRows b rs).history k ⟨day,0⟩ ⟨day,0⟩ = .ok c₁) :
    q ∈ closed c₁ ⟨day,0⟩ ⟨day,0⟩ ↔ q ∈ closed c₀ ⟨day,0⟩ ⟨day,0⟩ ∨ q ∈ slices k vs := by
  have yes := covered day k rs vs b d c₁ dates eq found after
  have result := origin d k _ q (addRows b rs) c₁ found after
  rw [insertedOnly,← origin d k _ q b c₀ found before] at result
  constructor
  · intro mem
    rcases result.mp mem with old|⟨x,m,who,_,why⟩
    · exact .inl old
    obtain ⟨id,p,h⟩ := dates x m
    simp [JournalRecords.posted] at h
    have tag : x.ground = .setoff id := h.1.1.1
    have extent : x.extent = .part p := h.1.1.2
    rcases why with ⟨_,_,range⟩|⟨perfHit,_⟩
    · rw [extent] at range
      simp only [Duty.range] at range
      split at range
      · contradiction
      cases range
      exact .inr ((membership k rs vs q eq).mpr ⟨x,m,who,extent⟩)
    simp [perf,tag] at perfHit
  · rintro (old|hit)
    · exact result.mpr (.inl old)
    exact yes q hit

end Obligations.Audit.LedgerUnion
