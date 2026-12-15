import Audit.BookElectionCourseStory
namespace Obligations.Audit.BookElectionCourse
open BookSlot BookStart ChoiceTiming ChoiceOfPerformance Consistency
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def equalSets (a b : List Picked) :=
  (a.all fun p => decide (p ∈ b)) && (b.all fun p => decide (p ∈ a))

theorem equalExact (a b : List Picked) :
    equalSets a b = true ↔ (fun p => p ∈ a) = (fun p => p ∈ b) := by
  simp only [equalSets,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
  constructor
  · intro u
    exact funext fun p => propext ⟨u.1 p,u.2 p⟩
  intro e
  exact ⟨fun p => (congrFun e p).mp,fun p => (congrFun e p).mpr⟩

def test (x w : Version) := decide (key x = key w) && sameCourse x.2.course w.2.course &&
  (dates x).all fun i => equalSets (choices x i) (choices w i)

theorem testExact (x w : Version) (eq : bank x = bank w) :
    test x w = true ↔ report x = report w := by
  have days : dates x = dates w := by rw [dates,dates,eq]
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,sameExact,List.all_eq_true,equalExact,
    report,Prod.mk.injEq]
  constructor
  · rintro ⟨⟨a,b⟩,h⟩
    refine ⟨a,b,?_⟩
    funext i
    by_cases u : i ∈ dates x
    · simp only [selections,← days,if_pos u,h i u]
    simp only [selections,← days,if_neg u]
  rintro ⟨a,b,e⟩
  refine ⟨⟨a,b⟩,?_⟩
  intro i u
  simpa only [selections,← days,if_pos u,Option.some.injEq] using congrFun e i

end Obligations.Audit.BookElectionCourse
