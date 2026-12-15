import Audit.BookTriggerDateTests
import Obligations.AssignmentForm
namespace Obligations.Audit.BookRecording
open ClaimTransfer
variable {K P : Type}
open Formality
open Surety (Moment)

theorem combined (x y z a : Level) :
    a.satisfies ((x.join y).join z) = true ↔
      a.satisfies x = true ∧ a.satisfies y = true ∧ a.satisfies z = true := by
  cases x <;> cases y <;> cases z <;> cases a <;> decide

variable [DecidableEq K] (f : FileFacts K P) (accept : Reference K P → Bool)
  (k : K) (t : Moment) (q : Knowledge)

def relevant (e : RegistryEntry K P) :=
  accept e.ref && e.registry == k && e.kind == .registered && !t.before e.time

def selected := f.entries.filter (relevant accept k t)

theorem registered (h : f.publicity = .ordinary) (r : f.originalRegistry = some k) :
    f.registrationAt accept t q = .ok .registered ↔
      (selected f accept k t).any (fun e => e.time.before f.agreed) = false ∧
      (selected f accept k t).isEmpty = false := by
  simp only [FileFacts.registrationAt,h,r,bind,Except.bind,pure,Except.pure]
  unfold selected relevant
  generalize f.entries.filter _ = es
  cases es.any (fun e => e.time.before f.agreed) <;> cases es.isEmpty <;>
    cases q <;> simp [throw]

theorem persists (t' : Moment) (q' : Knowledge) (h : f.publicity = .ordinary)
    (r : f.originalRegistry = some k) (time : t'.before t = false)
    (got : f.registrationAt accept t q = .ok .registered)
    (agreed : t.before f.agreed = false) :
    f.registrationAt accept t' q' = .ok .registered := by
  have clean : (selected f accept k t').any (fun e => e.time.before f.agreed) = false := by
    have old := ((registered f accept k t q h r).mp got).1
    rw [← Bool.not_eq_true,List.any_eq_true] at old ⊢
    rintro ⟨e,m,l⟩
    refine old ⟨e,?_,l⟩
    simp [selected,List.mem_filter,relevant] at m ⊢
    exact ⟨m.1,m.2.1,by simp [Moment.before] at agreed l ⊢; omega⟩
  have yes := ((registered f accept k t q h r).mp got).2
  refine (registered f accept k t' q' h r).mpr ⟨clean,?_⟩
  have m : ∃ e, e ∈ selected f accept k t := by
    cases z : selected f accept k t with
    | nil => simp [z,List.isEmpty] at yes
    | cons e xs => exact ⟨e,by simp⟩
  obtain ⟨e,mem⟩ := m
  have n : e ∈ selected f accept k t' := by
    simp [selected,List.mem_filter,relevant] at mem ⊢
    have := mem.2.2
    exact ⟨mem.1,mem.2.1,by simp [Moment.before] at this time ⊢; omega⟩
  cases z : selected f accept k t' with
  | nil => simp [z] at n
  | cons => rfl

end Obligations.Audit.BookRecording
