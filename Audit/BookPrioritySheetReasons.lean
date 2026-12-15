import Audit.BookPrioritySheetDecision
namespace Obligations.Audit.BookPrioritySheet
open BookPriority
inductive Reason where
  | special
  | nature
  | protectedInterest (third publicHarm : Bool)
  | general
  deriving DecidableEq

def reason (s n t p : Bool) : Reason :=
  if s then .special else if n then .nature else if t || p then .protectedInterest t p else .general

def reasons (x : Facts) :=
  (reason x.1.special x.1.nature false false,
    reason x.2.special x.2.nature x.2.third x.2.publicHarm)

def status (s n : Bool) (i : Level) : Status :=
  if i = .obligations then if n then .excluded else .applicable
  else if s then .applicable else .absent

def path (g : Ground) (s n : Bool) (i : Level) :=
  status s n i = .applicable ∧ ∃ pre post, route (source g) = pre ++ i :: post ∧
    ∀ j ∈ pre, status s n j = .absent

def explains (g : Ground) (s n t p : Bool) : Reason → Prop
  | .special => path g s n (specific g)
  | .nature => search (status s n) (route (source g)) = .excluded .obligations
  | .protectedInterest a b => path g s n .obligations ∧ (t || p) = true ∧ a = t ∧ b = p
  | .general => path g s n .obligations ∧ t = false ∧ p = false

theorem reasonExact (g : Ground) (s n t p : Bool) (v : Reason) :
    explains g s n t p v ↔ v = reason s n t p := by
  have e (i : Level) : path g s n i ↔ search (status s n) (route (source g)) = .chosen i :=
    (chosen_exact ..).symm
  have run : search (status s n) (route (source g)) =
      (if s then .chosen (specific g) else if n then .excluded .obligations else .chosen .obligations) := by
    cases g <;> cases s <;> cases n <;> rfl
  have ne : specific g ≠ .obligations := by cases g <;> decide
  cases v <;> cases s <;> cases n <;> cases t <;> cases p <;>
    simp [explains,reason,e,run,ne,Ne.symm ne]

def justified (x : Facts) (r : Reason × Reason) :=
  explains .enrichment x.1.special x.1.nature false false r.1 ∧
  explains .restitution x.2.special x.2.nature x.2.third x.2.publicHarm r.2

theorem justifiedExact (x : Facts) (r : Reason × Reason) :
    justified x r ↔ r = reasons x := by
  cases r
  simp [justified,reasonExact,reasons]

def sameReasons (x : Facts) (xs : List Facts) :=
  xs.all fun w => decide (reasons x = reasons w)

theorem traceExact (x : Facts) (xs : List Facts) :
    sameReasons x xs = true ↔ ∃ r, ∀ w ∈ x :: xs, justified w r := by
  simp only [sameReasons,List.all_eq_true,decide_eq_true_eq,justifiedExact]
  constructor
  · refine fun all => ⟨reasons x,?_⟩
    intro w h
    rcases List.mem_cons.mp h with rfl|m
    · rfl
    exact all w m
  rintro ⟨r,h⟩ w m
  exact (h x (by simp)).symm.trans (h w (by simp [m]))

end Obligations.Audit.BookPrioritySheet
