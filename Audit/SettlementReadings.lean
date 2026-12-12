import Audit.SettlementBook

namespace Obligations.Audit.SettlementReadings
open Consistency Composition SettlementPaths SettlementReview SettlementBook
open Penalty (MinimumUnitReading)

def under (s : MinimumUnitReading) : SettlementReview.Record → SettlementReview.Record
  | .award h _ => .award h s
  | r => r

def atMinimum (r : SettlementReview.Record) := missing (under .bookGap r)

def translate (s : MinimumUnitReading) (r : SettlementReview.Record) (n : Option Nat) :=
  if atMinimum r then
    match s with
    | .bookGap => none
    | .keepMinimum => some 1
  else n

theorem sameFacts (r : SettlementReview.Record) (a : Date) (s t : MinimumUnitReading) :
    eligible (under s r) a = eligible (under t r) a := by
  cases r <;> rfl

theorem boundary (r : SettlementReview.Record) (s : MinimumUnitReading) (n : Option Nat)
    (h : atMinimum r = true) :
    allowed (under s r) n = true ↔ n = translate s r n := by
  cases r with
  | award x reading =>
    rw [translate,if_pos h]
    simp [atMinimum,under,missing] at h
    cases s <;> cases n <;>
      simp [allowed,under,missing,fits,CourtAwardRange.awards,CourtAwardCandidates.inside,h.1,h.2]
    omega
  | _ => contradiction

theorem outside (r : SettlementReview.Record) (s t : MinimumUnitReading) (n : Option Nat)
    (h : atMinimum r ≠ true) :
    allowed (under s r) n = allowed (under t r) n := by
  cases r with
  | award x reading =>
    simp [atMinimum,under,missing] at h
    by_cases one : x.accrued.amount = 1
    · have pos : x.floor ≠ 0 := h one
      have le : 1 ≤ x.floor := by omega
      cases n <;> simp [allowed,under,missing,fits,CourtAwardRange.awards,one,pos,le]
    · cases n <;> simp [allowed,under,missing,fits,CourtAwardRange.awards,one]
  | _ => rfl

theorem transfer (r : SettlementReview.Record) (s t : MinimumUnitReading) (n : Option Nat)
    (h : allowed (under s r) n = true) :
    allowed (under t r) (translate t r n) = true ∧
    translate s r (translate t r n) = n := by
  by_cases b : atMinimum r = true
  · rw [boundary _ _ _ b]
    have eq := (boundary _ _ _ b).mp h
    exact ⟨by simp [translate,b],by simpa [translate,b] using eq.symm⟩
  · simp [translate,b,← outside r s t n b,h]

variable {I : Type} [DecidableEq I] (rs : I → SettlementReview.Record)
  (is : List I) (ps : List (Entry I)) (n : I → Option Nat)
  (s t : MinimumUnitReading)

def records (s : MinimumUnitReading) (i : I) := under s (rs i)
def choices (t : MinimumUnitReading) (i : I) := translate t (rs i) (n i)

theorem switch (roster : Roster is) (a : Date)
    (ok : audit (records rs s) is ps n a = true) :
    audit (records rs t) is ps (choices rs n t) a = true ∧
    choices rs (choices rs n t) s = n := by
  simp only [audit,records,choices,Bool.and_eq_true,List.all_eq_true] at *
  refine ⟨⟨ok.1,fun i hi => ?_⟩,?_⟩
  · obtain ⟨valid,accept⟩ := ok.2 i hi
    exact ⟨(sameFacts _ _ _ s).trans valid,(transfer _ _ t _ accept).1⟩
  · funext i
    exact (transfer _ _ t _ (ok.2 i (covers is roster i)).2).2

/-- Сопоставление двух полных исходов на одной выписке. Вне границы
одной копейки все четыре денежные графы остаются теми же. -/
theorem compareOutcomes (roster : Roster is) (a : Date)
    (ok : domain (records rs s) a) (out)
    (w : Witness (model (records rs s) is ps n) a out) :
    ∃ other, Witness (model (records rs t) is ps (choices rs n t)) a other ∧
      ∀ i, atMinimum (rs i) ≠ true → (other i).1 = (out i).1 := by
  have source := (audit_iff _ _ _ _ roster a).mpr ⟨ok,out,w⟩
  have target := (switch rs is ps n s t roster a source).1
  obtain ⟨other,v⟩ := ((audit_iff _ _ _ _ roster a).mp target).2
  refine ⟨other,v,?_⟩
  intro i h
  have orig := ((assemble _ _ _ _ roster a out).mp w).2 i
  have alt := ((assemble _ _ _ _ roster a other).mp v).2 i
  rw [exactLedger _ _ _ _ _ orig,exactLedger _ _ _ _ _ alt]
  simp [choices,translate,h]

end Obligations.Audit.SettlementReadings
