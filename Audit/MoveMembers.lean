import Audit.ChainIdentity

namespace Obligations.Audit.MoveMembers
open ClaimTransfer MoveHead MoveSchedule FileFlow MoveInventory MoveTrail MoveCount
open Surety (Moment)
variable {P I : Type} [DecidableEq P]
variable (c : Series String P I) (t : Moment)

def relevant (x : Deal P) :=
  x.proposal.move.right = c.base.claim.id ∧ t.before x.proposal.move.effective = false

theorem extended (s b : Data P) (x y : Deal P)
    (fresh : x.proposal.id ≠ c.base.proposal.id)
    (free : s.snd.snd.lookup x.proposal.id = none)
    (eq : b.snd.snd = (x.proposal.id,x) :: s.snd.snd) :
    registered c b y ↔ registered c s y ∨ y = x := by
  constructor
  · intro reg
    by_cases same : y.proposal.id = x.proposal.id
    · exact .inr (unique c b reg (add c s b x fresh eq) same)
    left
    simpa [registered,roster,List.lookup,eq,(beq_eq_false_iff_ne ..).mpr same] using reg
  rintro (old | rfl)
  · exact keep c s b x y old free eq
  exact add c s b _ fresh eq

theorem update (x y : Deal P) (s b : Data P)
    (ok : collectStep c t x s = .ok (.yield b)) :
    registered c b y ↔ registered c s y ∨ (y = x ∧ relevant c t x) := by
  simp only [collectStep] at ok
  split at ok
  · rename_i h
    cases ok
    have no : ¬ relevant c t x := by rintro ⟨eq,le⟩; simp [eq,le] at h
    simp [no]
  rename_i h
  have yes : relevant c t x := by simpa [relevant] using h
  simp only [yes,and_true]
  repeat' first | split at ok | contradiction | cases ok
  · rename_i prev lookup same
    have eq : prev = x := by simpa using same
    subst prev
    have fresh : x.proposal.id ≠ c.base.proposal.id := by assumption
    have reg : registered c s x := by
      simp [registered,roster,List.lookup,(beq_eq_false_iff_ne ..).mpr fresh,lookup]
    exact ⟨Or.inl,by rintro (old | rfl); exact old; exact reg⟩
  all_goals exact extended c s _ x y (by assumption) (by assumption) rfl

theorem inventory (xs : List (Deal P)) (s b : Data P) (y : Deal P)
    (ok : gather c t xs s = .ok b) :
    registered c b y ↔ registered c s y ∨ (y ∈ xs ∧ relevant c t y) := by
  induction xs generalizing s with
  | nil => cases ok; simp
  | cons x xs ih =>
    rw [gather,List.forIn.loop] at ok
    obtain ⟨step,h,e⟩ := (bind_ok ..).mp ok
    cases step with
    | done =>
      simp only [collectStep] at h
      repeat' first | split at h | contradiction | cases h
    | yield a =>
      rw [ih a e,update c t x y s a h,List.mem_cons]
      by_cases eq : y = x <;> by_cases yes : relevant c t x <;> simp [eq,yes,or_assoc]

theorem actual (ps : List (Deal P)) (ok : c.movesThrough t = .ok ps)
    (late : t.before c.base.proposal.move.effective = false) (x : Deal P) :
    x ∈ ps.reverse ↔ x = initial c ∨ (x ∈ c.subsequent ∧ relevant c t x) := by
  obtain ⟨s,rs,out,run,rows,loop,size,rfl⟩ := decompose c t ps late ok
  obtain ⟨a,rfl,front,completeList⟩ := MoveCount.complete c t s rs out run rows loop size
  rw [List.reverse_reverse]
  have init : registered c ⟨[],[],[]⟩ x ↔ x = initial c := by
    constructor
    · intro reg
      have m := stored _ _ _ reg
      simpa [roster] using m
    rintro rfl; exact initialRegistered _ _
  rw [← init,← inventory c t _ _ _ _ run]
  exact ⟨front.trail.known x,fun h => completeList _ (stored _ _ _ h)⟩

end Obligations.Audit.MoveMembers
