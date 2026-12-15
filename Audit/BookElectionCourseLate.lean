import Audit.BookElectionCourseJoint
namespace Obligations.Audit.BookElectionCourse
open BookSlot BookStart ChoiceTiming ChoiceOfPerformance Consistency
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

theorem excludes (x : Version) (i : Option Nat) (p : Picked)
    (debtor : x.2.holder = .debtor) (win : allows (x,i) p) (late : x.2.course.due < p.1) :
    ∀ b, x.2.course.start = some b → x.2.course.due < b := by
  intro b started
  by_cases timely : b ≤ x.2.course.due
  · let v : Row Bool := ⟨x.2.workTime,⟨.byPerformance b,true⟩⟩
    have m : v ∈ actions x i := by
      unfold actions
      rw [started]
      exact List.mem_append_of_mem_right _ (List.mem_cons_self ..)
    have valid : eligible x.2.holder x.2.course v :=
      ⟨b,rfl,x.2.course.validStart b started,by rw [right,if_pos timely,debtor];rfl⟩
    obtain ⟨e,k⟩ := (enters _ _ _ v m).mp valid
    have mem : (⟨v.span,e⟩ : Entry (terms x.2.holder)) ∈ full x.2.holder x.2.course (actions x i) :=
      (valid_iff ..).mpr ⟨v,m,k,rfl⟩
    have eq : b = e.day := Option.some.inj (at_date _ _ _ _ _ _ _ k).1
    obtain ⟨t,z,r,_,l,_⟩ := win
    have bound : z.pick.day ≤ e.day := by
      rcases l.2 _ mem with u | ⟨u,_⟩
      · exact Nat.le_of_lt u
      exact Nat.le_of_eq u
    omega
  omega

theorem stillDue (x : Version) (i : Option Nat) (p : Picked)
    (debtor : x.2.holder = .debtor) (win : allows (x,i) p) (late : x.2.course.due < p.1)
    (d : Nat) (seen : x.2.course.due < d) :
    state x.2.course .byDeadline d = .claimMain ∧
    (state x.2.course .lateAllowed d ≠ .claimMain ↔
      ∃ b, x.2.course.start = some b ∧ b ≤ d) := by
  have l := excludes x i p debtor win late
  have a : state x.2.course .byDeadline d = .claimMain := by
    rw [claim_iff,and_iff_right seen,← Bool.not_eq_true,started]
    rintro ⟨b,e,_,u|u⟩
    · exact Nat.not_le_of_lt (l b e) u
    contradiction
  refine ⟨a,?_⟩
  rw [← a,ne_comm,divergence]
  exact ⟨fun ⟨b,e,_,v⟩ => ⟨b,e,v⟩,fun ⟨b,e,v⟩ => ⟨b,e,l b e,v⟩⟩

end Obligations.Audit.BookElectionCourse
