import Audit.BatchCounterDaily

namespace Obligations.Audit.BatchCounterAsOf
open BatchCounterWindow BatchCounterExact BatchCounterClosed BatchCounterArchive
open BatchCounterSeries BatchCounterBands BatchCounterTotals BatchCounterDaily
open BatchSetoffSeries (File Case)
open Discharge ConfirmedCoverage
variable {P Q R : Type} [DecidableEq P]
variable (f : File P Q R) (dir : Directory P) (a : Case P)
  (hs : List (Instruction P)) (vs : List (Posting P)) (day : Nat)

def notices (d : Nat) : List (Instruction P) → List (Instruction P)
  | [] => []
  | h::tail => if h.filing.day ≤ d then h :: notices d tail else []

theorem restrict (past : Records P) (used : Nat) (t : follows f dir a past used hs vs) :
    follows f dir a past used (notices day hs) (through day vs) := by
  induction hs generalizing past used vs with
  | nil => cases vs <;> first | contradiction | exact t
  | cons h hs ih =>
    cases vs with
    | nil => contradiction
    | cons v vs =>
      obtain ⟨good,z,run,rfl,tail⟩ := t
      rw [notices,through]
      by_cases le : h.filing.day ≤ day
      · rw [if_pos le,if_pos (show (posting h z).row.day ≤ day from le)]
        exact ⟨good,z,run,rfl,ih _ _ _ tail⟩
      rw [if_neg le,if_neg (show ¬ (posting h z).row.day ≤ day from le)]
      trivial

noncomputable def snapshot := finalBook f dir (notices day hs)

def agrees (b early : Book String P) :=
  ∀ k d c₀ c₁ c₂ n₀ n₁ n₂,
    Plain d.case ⟨day,0⟩ →
    BatchCounterDelta.observation k d ⟨day,0⟩ ⟨day,0⟩ f.template.other c₀ n₀ →
    BatchCounterDelta.observation k d ⟨day,0⟩ ⟨day,0⟩ b c₁ n₁ →
    BatchCounterDelta.observation k d ⟨day,0⟩ ⟨day,0⟩ early c₂ n₂ →
    n₁ = n₂ ∧ ∀ p, p ∈ closed c₁ ⟨day,0⟩ ⟨day,0⟩ ↔ p ∈ closed c₂ ⟨day,0⟩ ⟨day,0⟩

def views (b : Book String P) :=
  daily f vs b ∧ ∀ d, ∃ early, snapshot f dir hs d = some early ∧
    replay f dir [] 0 (notices d hs) = some (through d vs) ∧
    matchesBook f (through d vs) d early ∧ exactBook f (through d vs) d early ∧
    agrees f d b early

theorem compatible (t : follows f dir a [] 0 hs vs) (ok : acceptable f vs) :
    ∃ b, finalBook f dir hs = some b ∧ views f dir hs vs b := by
  obtain ⟨b,h,days⟩ := allDays f dir a hs vs t ok
  refine ⟨b,h,days,fun d => ?_⟩
  have slice := restrict f dir a hs vs d [] 0 t
  have checked := BatchCounterPrefix.verified f vs d ok
  obtain ⟨early,r,results⟩ := allDays f dir a _ _ slice checked
  obtain ⟨_,_,le⟩ := BatchCounterPrefix.front vs d
  have fixed (xs : List (Posting P)) (all : ∀ v ∈ xs, v.row.day ≤ d) : through d xs = xs := by
    induction xs with
    | nil => rfl
    | cons v xs ih =>
      rw [through,if_pos (all v (.head _)),ih (fun u m => all u (.tail _ m))]
  obtain ⟨matchEarly,law,_⟩ := results d
  rw [fixed _ le] at matchEarly law
  refine ⟨early,r,computed f dir a _ _ _ _ slice,matchEarly,law,?_⟩
  intro k duty c₀ c₁ c₂ n₀ n₁ n₂ plain start last now
  have x := (days d).2.1 k duty c₀ c₁ n₀ n₁ plain start last
  have y := law k duty c₀ c₂ n₀ n₂ plain start now
  exact ⟨Nat.add_right_cancel (x.2.2.2.2.1.trans y.2.2.2.2.1.symm),
    fun p => (x.1 p).trans (y.1 p).symm⟩

end Obligations.Audit.BatchCounterAsOf
