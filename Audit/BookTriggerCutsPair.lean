import Audit.BookTriggerCutsEncode
namespace Obligations.Audit.BookTriggerCuts
open PerformanceTerm ConditionalPerformance UnilateralExercise BookTrigger
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
variable {P A : Type} {a : Agreement P A}

variable (xs : History) (os : Log a)
def minimum := canonical (rows xs os)

theorem minimumExact :
    test xs os = true ↔ agrees xs (minimum xs os) os := by
  rw [test,Bool.and_eq_true,check_iff,possible,canonical_iff,agreesExact]
  rfl

theorem pairExact :
    test xs os = true ↔ ∀ o ∈ os, ∀ p ∈ os, test xs [o,p] = true := by
  constructor
  · intro h o u p v
    obtain ⟨f,g⟩ := (testExact ..).mp h
    refine (testExact ..).mpr ⟨f,?_⟩
    intro q m
    simp at m
    rcases m with rfl|rfl <;> exact g _ (by assumption)
  intro pairs
  rw [test,Bool.and_eq_true,List.all_eq_true,check_iff,pairwise_iff]
  constructor
  · intro o m
    exact ((Bool.and_eq_true ..).mp (pairs o m o m)).1 |> fun h =>
      List.all_eq_true.mp h o (by simp)
  intro r u s v
  obtain ⟨o,m,k⟩ := (member ..).mp u
  obtain ⟨p,l,w⟩ := (member ..).mp v
  obtain ⟨fs,h⟩ := (testExact ..).mp (pairs o m p l)
  refine ⟨fs,?_⟩
  intro z t
  simp at t
  rcases t with rfl|rfl
  · exact ((encodeExact ..).mp (h o (by simp))).2 _ k
  exact ((encodeExact ..).mp (h p (by simp))).2 _ w

theorem forced (ok : test xs os = true) (x : Claim a) :
    (∀ fs, agrees xs fs os → succeeds x xs fs) ↔ succeeds x xs (minimum xs os) := by
  constructor
  · exact fun h => h _ ((minimumExact ..).mp ok)
  intro h fs g
  obtain ⟨e,c⟩ := (keyExact ..).mp h
  exact (keyExact ..).mpr ⟨e,least ((agreesExact ..).mp g).2 _ _ c⟩

theorem splitExact (x : Claim a) :
    (test xs (.exercise x true :: os) && test xs (.exercise x false :: os)) = true ↔
      ∃ f g, agrees xs f os ∧ agrees xs g os ∧ succeeds x xs f ∧ ¬ succeeds x xs g := by
  simp only [Bool.and_eq_true,testExact,agrees,List.forall_mem_cons,holds,iff_true,
    Bool.false_eq_true,iff_false]
  exact ⟨fun ⟨⟨f,h,s⟩,g,k,t⟩ => ⟨f,g,s,t,h,k⟩,
    fun ⟨f,g,s,t,h,k⟩ => ⟨⟨f,h,s⟩,g,k,t⟩⟩

end Obligations.Audit.BookTriggerCuts
