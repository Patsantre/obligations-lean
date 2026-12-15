import Audit.MoveDates

namespace Obligations.Audit.MoveInventory
open ClaimTransfer MoveHead MoveSchedule FileFlow
open Surety (Moment)
variable {P I : Type} [DecidableEq P]
variable (c : Series String P I)

def initial : Deal P := ⟨c.base.proposal,none⟩
def parent (id : String) : Option String :=
  if id = c.base.proposal.id then none else
    match (c.immediateLinks.filter (·.2 == id)).eraseDups with
    | [(k,_)] => some k
    | _ => none

def roster (s : Data P) : Children P := (c.base.proposal.id,initial c) :: s.snd.snd

def registered (s : Data P) (x : Deal P) :=
  (roster c s).lookup x.proposal.id = some x

def Valid (s : Data P) :=
  (∀ a ∈ s.fst, registered c s a.2 ∧ parent c a.2.proposal.id = some a.1) ∧
  (∀ r ∈ s.snd.fst, registered c s r.event ∧ parent c r.event.proposal.id = none)

theorem initialRegistered (s : Data P) : registered c s (initial c) := by
  simp [registered,roster,initial,List.lookup]

theorem unique (s : Data P) {x y : Deal P} (a : registered c s x) (b : registered c s y)
    (eq : x.proposal.id = y.proposal.id) : x = y := by
  unfold registered at *
  rw [eq,b] at a
  exact (Option.some.inj a).symm

theorem keep (s t : Data P) (x y : Deal P)
    (old : registered c s y) (free : s.snd.snd.lookup x.proposal.id = none)
    (eq : t.snd.snd = (x.proposal.id,x) :: s.snd.snd) : registered c t y := by
  by_cases first : y.proposal.id = c.base.proposal.id
  · have e := unique c s old (initialRegistered c s) first
    rw [e]; exact initialRegistered c t
  simp [registered,roster,List.lookup,(beq_eq_false_iff_ne ..).mpr first] at old
  have ne : y.proposal.id ≠ x.proposal.id := by
    intro same
    rw [same,free] at old
    contradiction
  simp [registered,roster,List.lookup,eq,(beq_eq_false_iff_ne ..).mpr first,(beq_eq_false_iff_ne ..).mpr ne,old]

theorem add (s t : Data P) (x : Deal P) (fresh : x.proposal.id ≠ c.base.proposal.id)
    (eq : t.snd.snd = (x.proposal.id,x) :: s.snd.snd) : registered c t x := by
  simp [registered,roster,List.lookup,eq,(beq_eq_false_iff_ne ..).mpr fresh]

variable (cut : Moment)
theorem step (s : Data P) (x : Deal P) (out) (prior : Valid c s)
    (ok : collectStep c cut x s = .ok out) :
    ∃ b, out = .yield b ∧ Valid c b := by
  simp only [collectStep] at ok
  repeat' first | split at ok | contradiction | cases ok
  all_goals
    refine ⟨_,rfl,?_⟩
    first | exact prior | skip
  all_goals
    have free : s.snd.snd.lookup x.proposal.id = none := by assumption
    have fresh : x.proposal.id ≠ c.base.proposal.id := by assumption
    constructor
    · intro a m
      first
      | rcases List.mem_cons.mp m with rfl | m
        · exact ⟨add c s _ x fresh rfl,by simp_all [parent]⟩
        · exact ⟨keep c s _ x _ (prior.1 a m).1 free rfl,(prior.1 a m).2⟩
      | exact ⟨keep c s _ x _ (prior.1 a m).1 free rfl,(prior.1 a m).2⟩
    · intro r m
      first
      | rcases List.mem_cons.mp m with rfl | m
        · exact ⟨add c s _ x fresh rfl,by simp_all [parent]⟩
        · exact ⟨keep c s _ x _ (prior.2 r m).1 free rfl,(prior.2 r m).2⟩
      | exact ⟨keep c s _ x _ (prior.2 r m).1 free rfl,(prior.2 r m).2⟩

theorem gatherValid (xs : List (Deal P)) (s b : Data P) (prior : Valid c s)
    (ok : gather c cut xs s = .ok b) : Valid c b := by
  induction xs generalizing s with
  | nil => cases ok; exact prior
  | cons x xs ih =>
    rw [gather,List.forIn.loop] at ok
    obtain ⟨_,h,e⟩ := (bind_ok ..).mp ok
    obtain ⟨a,rfl,good⟩ := step c cut s x _ prior h
    exact ih a good e

end Obligations.Audit.MoveInventory
