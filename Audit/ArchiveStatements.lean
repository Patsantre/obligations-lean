import Audit.ArchiveDecision

/- Наблюдения относятся к фактически выбранному исходу и не участвуют
в проверке допустимости архивного файла. -/
namespace Obligations.Audit.ArchiveStatements
open ArchiveCalendar ArchiveInputs ArchiveDecision CourtArchiveRealization CourtAwardParagraphs
open CourtAwardCandidates (amounts amounts_exact)
open CourtAwardRange (Awards)
variable {K P T : Type} [DecidableEq K] [DecidableEq P]
variable (s : Source K P) (dates : T → Observation)
abbrev Claim := Option Nat → Option (Nat × Nat) → Prop
variable (claims : T → Claim)

def Holds (o : Outcome) (t : T) := AtDate s (dates t) o ∧
  claims t o.choice (o.balances (dates t).cut (dates t).known)

def Compatible (ts : List T) := ∃ o, (courtRange s.hearing).admits o.choice ∧
  ∀ t ∈ ts, Holds s dates claims o t

def Joint := ∃ o, (courtRange s.hearing).admits o.choice ∧ ∀ t, Holds s dates claims o t

theorem normalized (ok : ∀ t, Valid s (dates t)) (o : Outcome) (t : T)
    (h : Holds s dates claims o t) : Holds s dates claims (canonical s o.choice) t := by
  refine ⟨normalize _ _ (ok t) o h.1,?_⟩
  have v := h.2
  rw [determined _ _ (ok t) _ h.1] at v
  exact v

theorem anchored (ok : ∀ t, check s (dates t) = true) (t : T)
    (r : Damages.PenaltyAward K P) (visible : ((dates t).fromFile s.file).file.penalty = some r) :
    Joint s dates claims ↔ ∀ u, Compatible s dates claims [t,u] := by
  constructor
  · rintro ⟨o,w,h⟩ u
    exact ⟨o,w,fun i _ => h i⟩
  intro pairs
  have valid := fun i => (check_iff ..).mp (ok i)
  refine ⟨history s,allowed s,?_⟩
  intro u
  obtain ⟨o,_,h⟩ := pairs u
  have eq := ((h t (.head _)).1.2 (dates t) (.head _)).2.2.1 r visible
  have same := eq.trans (binding s _ (valid t) r visible).symm
  have v := normalized _ _ _ valid o u (h u (.tail _ (.head _)))
  rw [same] at v
  exact v

def choices : Awards → List (Option Nat)
  | .openMinimum => [none]
  | .interval l h => (amounts (.interval l h)).map some

theorem covers (r : Awards) (x : Option Nat) : x ∈ choices r ↔ r.admits x := by
  cases r <;> cases x <;> simp [choices,List.mem_map,amounts_exact,Awards.admits]

theorem select {X : Type} (p : X → T → Prop) (xs : List X) :
    ∃ ts : List T, ts.length ≤ xs.length ∧
      ∀ x ∈ xs, (∀ t ∈ ts, p x t) → ∀ t, p x t := by
  induction xs with
  | nil => exact ⟨[],Nat.le_refl _,by simp⟩
  | cons a xs ih =>
    obtain ⟨ts,len,rest⟩ := ih
    by_cases h : ∀ t, p a t
    · refine ⟨ts,Nat.le_succ_of_le len,?_⟩
      intro x m ok
      rcases List.mem_cons.mp m with rfl | k
      · exact h
      · exact rest x k ok
    · obtain ⟨t,bad⟩ := Classical.not_forall.mp h
      refine ⟨t::ts,Nat.succ_le_succ len,?_⟩
      intro x m ok
      rcases List.mem_cons.mp m with rfl | k
      · exact False.elim (bad (ok t (.head _)))
      · exact rest x k (fun i mi => ok i (.tail _ mi))

theorem finite_test (ok : ∀ t, Valid s (dates t)) :
    Joint s dates claims ↔ ∀ ts : List T,
      ts.length ≤ (choices (courtRange s.hearing)).length → Compatible s dates claims ts := by
  constructor
  · rintro ⟨o,w,h⟩ ts _
    exact ⟨o,w,fun i _ => h i⟩
  intro small
  obtain ⟨ts,len,all⟩ := select (fun n => Holds s dates claims (canonical s n))
    (choices (courtRange s.hearing))
  obtain ⟨o,w,h⟩ := small ts len
  exact ⟨canonical s o.choice,w,all o.choice ((covers ..).mpr w)
    (fun i m => normalized _ _ _ ok _ _ (h i m))⟩

def amountsDue (total : Nat) (penalty damages : Option Nat) : Claim :=
  fun _ b => ∃ p d, b = some (p,d) ∧ p+d = total ∧
    (∀ n, penalty = some n → p = n) ∧ (∀ n, damages = some n → d = n)

end Obligations.Audit.ArchiveStatements
