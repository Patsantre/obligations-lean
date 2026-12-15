import Audit.BookTriggerCutsKey
namespace Obligations.Audit.BookTriggerCuts
open PerformanceTerm ConditionalPerformance UnilateralExercise BookTrigger
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
variable {P A : Type} {a : Agreement P A}

inductive Observation (a : Agreement P A) where
  | status (r : Request)
  | exercise (x : Claim a) (yes : Bool)

variable (xs : History) (fs : List AbsenceFinding)

def holds : Observation a → Prop
  | .status r => result (xs r.day) fs r.day r.last = r.expected
  | .exercise x yes => (succeeds x xs fs ↔ yes = true)

def admissible : Observation a → Bool
  | .status r => !(earliest r.day (xs r.day)).any (· ≤ r.last) || decide (r.expected = .failed)
  | .exercise x yes => !yes || enabled x xs

def encode : Observation a → List Request
  | .status r => if (earliest r.day (xs r.day)).any (· ≤ r.last) then [] else [r]
  | .exercise x yes =>
    if enabled x xs then [⟨key x,x.last,if yes then .met x.last else .evidenceMissing⟩] else []

theorem missing (x : Claim a) (e : enabled x xs = true) :
    result [] fs (key x) x.last = .evidenceMissing ↔ ¬ covers fs (key x) x.last := by
  obtain ⟨t,_⟩ := ready x xs e
  have c := Nat.not_lt_of_ge t
  have eq : fs.any (fun f => f.availableOn ≤ key x && x.last ≤ f.coversThrough) = true ↔
      covers fs (key x) x.last := by simp [covers,List.any_eq_true]
  rw [result_rule,if_neg (by simp [earliest,Option.any]),if_neg c,← eq]
  split <;> simp_all

theorem encodeExact (o : Observation a) :
    holds xs fs o ↔ admissible xs o = true ∧ matchesAll [] (encode xs o) fs := by
  cases o with
  | status r =>
    cases e : (earliest r.day (xs r.day)).any (· ≤ r.last) <;>
      simp [holds,admissible,matchesAll,encode,result_rule,e,show (earliest r.day []).any (· ≤ r.last) = false from rfl] <;> exact eq_comm
  | exercise x yes =>
    by_cases h : enabled x xs = true
    · have u : ¬ byDate [] (key x) x.last := by simp [byDate]
      cases yes <;> simp [holds,admissible,encode,h,matchesAll,keyExact,missing xs fs x h,met_iff,u]
    cases yes <;> simp [holds,admissible,encode,h,matchesAll,keyExact]

abbrev Log (a : Agreement P A) := List (Observation a)
def rows : Log a → List Request
  | [] => []
  | o :: os => encode xs o ++ rows os

theorem member (os : Log a) (r : Request) :
    r ∈ rows xs os ↔ ∃ o ∈ os, r ∈ encode xs o := by
  induction os with
  | nil => simp [rows]
  | cons o os ih =>
    simp [rows,ChoiceLossBook.mem_append,List.mem_cons,or_and_right,exists_or,ih]

def agrees (os : Log a) := ∀ o ∈ os, holds xs fs o

theorem agreesExact (os : Log a) :
    agrees xs fs os ↔ os.all (admissible xs) = true ∧ matchesAll [] (rows xs os) fs := by
  simp only [agrees,encodeExact,List.all_eq_true,matchesAll,member]
  constructor
  · intro h
    refine ⟨fun o m => (h o m).1,?_⟩
    rintro r ⟨o,m,v⟩
    exact (h o m).2 r v
  rintro ⟨h,g⟩ o m
  exact ⟨h o m,fun r u => g r ⟨o,m,u⟩⟩

def test (os : Log a) := os.all (admissible xs) && BookTrigger.check [] (rows xs os)

theorem testExact (os : Log a) :
    test xs os = true ↔ ∃ fs, agrees xs fs os := by
  simp only [test,Bool.and_eq_true,check_iff,possible,agreesExact]
  exact ⟨fun ⟨h,f,k⟩ => ⟨f,h,k⟩,fun ⟨f,h,k⟩ => ⟨h,f,k⟩⟩

end Obligations.Audit.BookTriggerCuts
