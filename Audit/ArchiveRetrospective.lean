import Audit.ArchiveRevisionReview

/- Отдельная реконструкция. До первого решения для ретроспективной
сверки берётся присуждение по первому акту. -/
namespace Obligations.Audit.ArchiveRetrospective
open ArchiveCalendar ArchiveInputs ArchiveRevisions ArchiveDecision ArchiveTimeline
open CourtArchiveRealization CourtAwardParagraphs ArchiveRevisionReview
variable {K P T : Type} [DecidableEq K] [DecidableEq P]
variable (s : Source K P) (rs : List (Act K P))

def oldest : List (Act K P) → Option (Act K P)
  | [] => none
  | [r] => some r
  | _::q::qs => oldest (q::qs)

def seed := selected (install s (oldest rs))

theorem admissible : (courtRange s.hearing).admits (seed s rs) :=
  allowed (install s (oldest rs))

def replay (d : Observation) := snapshot s rs (seed s rs) d

theorem unchanged (r q : Act K P) (d : Observation) (late : d.known.before r.doc.known = true) :
    replay s (r::q::rs) d = replay s (q::rs) d := by
  unfold replay seed
  rw [oldest,stable _ _ _ _ _ late]

theorem single (r : Act K P) (d : Observation) :
    let full := install s (some r)
    let o := replay s [r] d
    check (archive s [r] d) d = check full d ∧
    o.choice = (history full).choice ∧
    o.balances d.cut d.known = (history full).balances d.cut d.known := by
  cases h : d.known.before r.doc.known <;>
    simp [replay,snapshot,archive,active,ArchiveRevisions.visible,List.filter,h,
      seed,oldest,history,canonical,check,Observation.fromFile,install,Option.filter]

variable (dates : T → Observation) (claims : T → ArchiveStatements.Claim)

def Joint := ∃ o, Realizes s rs dates o ∧ (o none).choice = seed s rs ∧ ∀ t,
  let d := dates t
  let x := o (key d.known rs)
  claims t x.choice (x.balances d.cut d.known)

theorem exact (ok : Ready s rs dates) :
    Joint s rs dates claims ↔ ∀ t, Agrees s rs dates claims (seed s rs) t := by
  constructor
  · rintro ⟨o,w,e,h⟩ t
    obtain ⟨a,b⟩ := observable _ _ _ ok o w t
    have v := h t
    dsimp only at v
    rw [a,b,e] at v
    exact v
  · intro h
    refine ⟨_,ArchiveTimeline.simultaneous _ _ _ ok _ (admissible s rs),rfl,fun t => ?_⟩
    dsimp only
    rw [project s rs ok.2.1]
    exact h t

theorem implies (h : Joint s rs dates claims) : ArchiveTimeline.Joint s rs dates claims := by
  obtain ⟨o,w,_,g⟩ := h
  exact ⟨o,w,g⟩

def audit (ts : List Detail) : Result :=
  if valid s rs ts then
    if courtRange s.hearing = .openMinimum then .unresolved
    else if matchesAll s rs ts (seed s rs) then .consistent (seed s rs)
    else .conflict
  else .invalid

theorem accepted (ts : List Detail) :
    audit s rs ts = .consistent (seed s rs) ↔
      Ready s rs (ArchiveRevisionReview.dates ts) ∧ courtRange s.hearing ≠ .openMinimum ∧
      Joint s rs (ArchiveRevisionReview.dates ts) (ArchiveRevisionReview.claims ts) := by
  unfold audit
  split
  · rename_i h
    have ok := (valid_iff ..).mp h
    rw [exact _ _ _ _ ok,← matches_iff]
    split <;> (try split) <;> simp_all
  · rename_i h
    simp [← valid_iff,h]

theorem after_first (ts : List Detail) (ok : Ready s rs (ArchiveRevisionReview.dates ts))
    (seen : pinned rs ts = true) :
    Joint s rs (ArchiveRevisionReview.dates ts) (ArchiveRevisionReview.claims ts) ↔
      ArchiveTimeline.Joint s rs (ArchiveRevisionReview.dates ts) (ArchiveRevisionReview.claims ts) := by
  refine ⟨implies _ _ _ _,?_⟩
  intro h
  obtain ⟨n,_,all⟩ := (ArchiveTimeline.exact _ _ _ _ ok).mp h
  apply (exact _ _ _ _ ok).mpr
  exact (matches_iff ..).mp (insensitive s rs ts seen n _ ((matches_iff ..).mpr all))

end Obligations.Audit.ArchiveRetrospective
