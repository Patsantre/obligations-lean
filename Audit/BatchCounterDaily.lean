import Audit.BatchCounterWindow

namespace Obligations.Audit.BatchCounterDaily
open BatchCounterWindow BatchCounterExact BatchCounterClosed BatchCounterArchive
open BatchCounterSeries BatchCounterBands BatchCounterTotals BatchPayments
open BatchSetoffSeries (File Case)
open Discharge ConfirmedCoverage
variable {P Q R : Type} [DecidableEq P]
variable (f : File P Q R) (dir : Directory P) (a : Case P)
  (hs : List (Instruction P)) (vs : List (Posting P)) (day : Nat)

theorem union (early late : Records P) (pen : pending day late)
    (dates : dated day early)
    (ps : ∀ k, parts k early = ((slices k vs).map Extent.part).reverse) :
    matchesBook f vs day (addRows f.template.other (late ++ early)) := by
  intro k d c₀ c₁ found before after q
  have result := LedgerUnion.origin d k _ q (addRows f.template.other (late ++ early)) c₁ found after
  rw [LedgerUnion.insertedOnly,← LedgerUnion.origin d k _ q f.template.other c₀ found before] at result
  constructor
  · intro mem
    rcases result.mp mem with old|⟨x,m,who,_,why⟩
    · exact .inl old
    rcases (ChoiceLossBook.mem_append ..).mp m with later|prior
    · obtain ⟨id,tag,unknown⟩ := pen x later
      simp [LedgerRow.effect,LedgerRow.direct,LedgerRow.perf,tag,unknown,
        Ground.applies,Delay.together] at why
    obtain ⟨id,p,h⟩ := dates x prior
    simp [JournalRecords.posted] at h
    have tag : x.ground = .setoff id := h.1.1.1
    have extent : x.extent = .part p := h.1.1.2
    rcases why with ⟨_,_,range⟩|⟨perfHit,_⟩
    · rw [extent] at range
      simp only [Duty.range] at range
      split at range
      · contradiction
      cases range
      exact .inr ((membership k early vs q (ps k)).mpr ⟨x,prior,who,extent⟩)
    simp [LedgerRow.perf,tag] at perfHit
  · rintro (old|hit)
    · exact result.mpr (.inl old)
    obtain ⟨r,m,target,ext⟩ := (membership k early vs q (ps k)).mp hit
    obtain ⟨id,p,yes⟩ := dates r m
    rw [target] at yes
    have same := yes
    simp [JournalRecords.posted,ext] at same
    have e : q = p := same.1.1.2
    subst p
    have inside : r ∈ late ++ early := (ChoiceLossBook.mem_append ..).mpr (.inr m)
    exact (JournalRecords.confirmed (addRows f.template.other (late ++ early)) k _ _ id d c₁
      found after q r ((ChoiceLossBook.mem_append ..).mpr (.inl inside)) yes).2

def daily (b : Book String P) :=
  ∀ d, matchesBook f (through d vs) d b ∧ exactBook f (through d vs) d b ∧
    sum (fun k => charge k (through d vs)) (keys vs) =
      BatchSetoffDates.applied d (BatchCounterOrder.actual vs)

theorem allDays (t : follows f dir a [] 0 hs vs) (ok : acceptable f vs) :
    ∃ b, finalBook f dir hs = some b ∧ daily f vs b := by
  have one (d : Nat) : ∃ b, finalBook f dir hs = some b ∧ matchesBook f (through d vs) d b := by
    obtain ⟨early,late,done,pen,dates,ps⟩ := splitAtDay d f dir a [] 0 0 hs vs t ok.1
    rw [List.append_nil] at done
    exact ⟨_,by rw [finalBook,done]; rfl,union f _ d early late pen dates ps⟩
  obtain ⟨b,h,_⟩ := one 0
  refine ⟨b,h,fun d => ?_⟩
  obtain ⟨other,e,same⟩ := one d
  cases Option.some.inj (h.symm.trans e)
  exact ⟨same,fromHistory f _ d (BatchCounterPrefix.verified f vs d ok) b same,totalAt d vs⟩

end Obligations.Audit.BatchCounterDaily
