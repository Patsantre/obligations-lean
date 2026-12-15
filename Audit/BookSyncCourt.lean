import Audit.BookSyncFault
namespace Obligations.Audit.BookSync
open BookFill BookFill.Intake BookReadings AssignedSetoff
open Surety (Moment)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
variable {P B T : Type} [DecidableEq P] [DecidableEq B] [DecidableEq T]
open Consistency Composition BookSetoffIntake
open BookPositive BookSemantic BookUnified BookLedger Versions Versions.Catalog
variable {I K : Type}

def filing (n : Nat) (_ : Unit) := form actual (n,false)
def key (_ : Unit) := 0
def file (_ : Unit) := BookSetoffIntake.evidence
def freeze (b : Bool) (_ : Unit) := b

theorem submitted (n : Nat) (b : Bool) :
    BookPositive.archive (filing n) (freeze b) key file := by
  obtain ⟨ps,_,_,_,all⟩ := live105.1
  let i := (n,false)
  let x := row (ps i) b
  refine ⟨fun _ => ps i,⟨fun _ => x.award,fun _ => x.amount⟩,
    fun j => if j = 0 then some actual else none,?_,?_⟩
  · intro j v
    by_cases e : j = 0
    · subst j
      exact ⟨fun h => ⟨(),rfl,Option.some.inj h⟩,fun ⟨_,_,h⟩ => congrArg some h⟩
    simp [e,key,Ne.symm e]
  exact fun _ => ⟨(all i).1,⟨fun _ h => h,fun _ h => h⟩,(all i).2.2⟩

theorem freeze_row (n : Nat) (b : Bool) :
    BookPositive.summarize (filing n ()) (freeze b ()) = some (row (Examples.series (n,false)) b) := by
  obtain ⟨src,all,_⟩ := Examples.infinite105
  let i := (n,false)
  have old := (Desk.summary_exact (Examples.paperwork i) b sarbash (row (Examples.series i) b)).mpr
    ⟨Examples.series i,⟨Examples.originals i,_,src i,(all i).choose_spec⟩,rfl⟩
  unfold filing form
  rw [common]
  exact ((extends_old ..).mp old).1

theorem court105 (n : Nat) (b : Bool) :
    solution (filing n) (freeze b) key file history 17 ↔
      b = false ∨ Events.decideAmount (Examples.series (n,false)).q (some n) = some 16 := by
  rw [system_iff _ _ _ _ history _ (BookSemantic.nonempty .author)]
  have ok := submitted n b
  have mem : (17 : Int) ∈ solutions history.history.rows := by change (17 : Int) ∈ solutions [firstRecord]; decide
  have time : ∀ i, timely history ((filing n) i).fin := fun _ => in_time _ _
  rw [and_iff_right ok,and_iff_right mem,and_iff_right time]
  have unit (p : Unit → Prop) : (∀ i, p i) ↔ p () := ⟨fun h => h (),fun h _ => h⟩
  rw [unit,freeze_row,Desk.agrees_exact,compatibleRows]
  cases b
  · exact iff_of_true ⟨fun _ _ _ _ h => (by cases h),
      fun _ _ _ u v => Option.some.inj (u.symm.trans v)⟩ (.inl rfl)
  constructor
  · intro eq
    exact .inr (eq.1 rfl _ _ rfl rfl).symm
  rintro (wrong | eq)
  · contradiction
  refine ⟨?_,fun _ _ _ u v => Option.some.inj (u.symm.trans v)⟩
  intro _ _ _ h g
  exact (Option.some.inj h).symm.trans (eq.symm.trans (Option.some.inj g))

theorem independent_conflict :
    solution (filing 15) (freeze false) key file history 17 ∧
    ¬solution (filing 15) (freeze true) key file history 17 ∧
    solution (filing 16) (freeze true) key file history 17 := by
  exact ⟨(court105 ..).mpr (.inl rfl),fun h => by
    have bad := (court105 ..).mp h
    rcases bad with h|h
    · contradiction
    change some 15 = some 16 at h
    contradiction,(court105 ..).mpr (.inr rfl)⟩

end Obligations.Audit.BookSync
