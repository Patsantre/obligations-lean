import Audit.BookElectionCourseState
namespace Obligations.Audit.BookElectionCourse
open BookSlot BookStart ChoiceTiming ChoiceOfPerformance Consistency
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

structure Story where
  course : Course
  amount : Nat
  positive : 0 < amount
  holder : Holder
  notices : Rows
  workTime : Span
  payTime : Span
  expressesChoice : Bool

abbrev Version := BookQueuePeriods.Version × Story
variable (x : Version)
def fee := BookLivingRegister.paid x.1.1
def bank := BookLivingRegister.bank x.1.1
def dates := BookLivingRegister.options (bank x)
def payment := x.2.expressesChoice && fee x == x.2.amount

def actions (i : Option Nat) : Rows :=
  let work : Rows := match x.2.course.start with
    | some b => [⟨x.2.workTime,⟨.byPerformance b,true⟩⟩]
    | none => []
  let money : Rows := match i with
    | some d => if payment x then [⟨x.2.payTime,⟨.byPerformance d,false⟩⟩] else []
    | none => []
  x.2.notices ++ (work ++ money)

def choices (i : Option Nat) := answers (full x.2.holder x.2.course (actions x i))

def file : BookElection.File Nat :=
  ⟨x.1.1.2.award.payer,x.1.1.2.award.recipient,x.2.amount,x.2.positive,"ремонт",
   x.2.course.formed,x.2.course.due,x.2.course.due+1,x.2.course.ordered,Nat.lt_succ_self _⟩

def inactiveRights (q : Terms) (p : Bool) :=
  ¬ p = true ∨ q = .severalUnresolved ∨ q = .confirmedAlternative

def asAct (p : Bool) :=
  if p then (BookElection.pair (file x)).substitute else (BookElection.pair (file x)).main

theorem noActs (q : Terms) (p : Bool) :
    claim (file x) q (asAct x p) ↔ inactiveRights q p := by
  rw [presumption]
  cases p <;> simp [asAct,inactiveRights,(BookElection.pair (file x)).distinct,
    (BookElection.pair (file x)).distinct.symm]

abbrev Key := Nat × Nat × Nat × Nat × Nat × Holder × Bool
def key : Key :=
  ((file x).buyer,(file x).seller,x.2.amount,x.2.course.formed,x.2.course.due,x.2.holder,payment x)

abbrev Map := Option Nat → Option (Picked → Prop)
def selections : Map := fun i =>
  if i ∈ dates x then some (fun p => p ∈ choices x i) else none

def represents (i : Option Nat) (z : Picked → Prop) :=
  (∀ p, z p ↔ explains x.2.holder x.2.course (actions x i) p) ∧
  ((∀ p, ¬ z p) ↔ ∀ v ∈ actions x i, ¬ eligible x.2.holder x.2.course v)

theorem representsExact (i : Option Nat) (z : Picked → Prop) :
    represents x i z ↔ z = (fun p => p ∈ choices x i) := by
  simp only [represents,explainsExact,idle]
  constructor
  · intro h
    exact funext fun p => propext (h.1 p)
  rintro rfl
  refine ⟨fun _ => Iff.rfl,?_⟩
  unfold choices
  cases answers (full x.2.holder x.2.course (actions x i)) <;> simp
  rename_i a _
  exact ⟨a,fun h => False.elim (h rfl)⟩

abbrev Report := Key × (Policy → Nat → State) × Map
def report : Report := (key x,state x.2.course,selections x)

def supports (y : Report) :=
  y.1 = key x ∧ follows x.2.course y.2.1 ∧
  (x.2.holder = .debtor → ∀ q p, claim (file x) q (asAct x p) ↔ inactiveRights q p) ∧
  ∀ i, if i ∈ dates x then ∃ z, y.2.2 i = some z ∧ represents x i z else y.2.2 i = none

theorem supportsExact (y : Report) : supports x y ↔ y = report x := by
  simp only [supports,followsExact,representsExact]
  constructor
  · rintro ⟨e,h,_,u⟩
    refine Prod.ext e (Prod.ext h ?_)
    funext i
    specialize u i
    by_cases k : i ∈ dates x
    · rw [if_pos k] at u
      obtain ⟨_,v,rfl⟩ := u
      simpa only [report,selections,if_pos k] using v
    simpa only [report,selections,if_neg k] using u
  rintro rfl
  refine ⟨rfl,rfl,fun _ => noActs x,?_⟩
  intro i
  split
  · exact ⟨_,by simp [report,selections, *],rfl⟩
  simp [report,selections, *]

end Obligations.Audit.BookElectionCourse
