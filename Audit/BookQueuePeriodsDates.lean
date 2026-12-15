import Audit.BookQueuePeriodsLine
namespace Obligations.Audit.BookQueuePeriods
open BookLivingRegister PaymentComponents PaymentAllocation MaintenanceConsistency MaintenancePayments
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem stable (f : Dossier) (o : Priority) (s : Side) (d : Nat) (no : d+1 ∉ events f) :
    line f o s (d+1) = line f o s d := by
  have e := fixedCut f d no
  simp only [events,List.mem_cons,not_or] at no
  have ne : d+1 ≠ (f.award.period s).dueDay := by cases s;exact no.2.1;exact no.2.2.1
  simp only [line,e,show d+1 < (f.award.period s).dueDay ↔ d < (f.award.period s).dueDay by omega]

def compareLines (f g : Dossier) (o p : Priority) (s : Side) :=
  (events f ++ events g).all fun d => decide (line f o s d = line g p s d)

theorem compareLinesExact (f g : Dossier) (o p : Priority) (s : Side) :
    compareLines f g o p s = true ↔ line f o s = line g p s := by
  simp only [compareLines,List.all_eq_true,decide_eq_true_eq,BookReceiveRegister.inBoth]
  constructor
  · intro all
    funext d
    induction d with
    | zero => exact all 0 (by simp [events])
    | succ d ih =>
      by_cases e : d+1 ∈ events f ∨ d+1 ∈ events g
      · exact all _ e
      rw [not_or] at e
      rw [stable f o s d e.1,stable g p s d e.2,ih]
  intro h d _
  rw [h]

abbrev Version := Case × (Side → Option Priority)
def policy (x : Version) (s : Side) := BookQueue.priority (x.2 s)
def sides := [Side.first,.second]
abbrev Chart := Mode → Side → Option Nat → Option (Nat → Line)
def chart (x : Version) : Chart := fun m s i =>
  if i ∈ options (bank x.1) then some (line (file x.1 m i) (policy x s) s) else none

def matchesRules (x : Version) (y : Chart) :=
  ∀ m s i, let f := file x.1 m i
    (∀ d u, BookImpute.choose (request f.award u) = .ok (order u) ∧
      datedOrder f.award.first.dueDay f.award.second.dueDay .unsecured .unsecured d u = order u) ∧
    if i ∈ options (bank x.1) then
      ∃ z, y m s i = some z ∧ ∀ d, proper f (policy x s) s d (z d)
    else y m s i = none

theorem matchesExact (x : Version) (y : Chart) : matchesRules x y ↔ y = chart x := by
  simp only [matchesRules,properExact]
  constructor
  · intro h
    funext m s i
    have t := (h m s i).2
    by_cases u : i ∈ options (bank x.1)
    · rw [if_pos u] at t
      obtain ⟨z,e,q⟩ := t
      simp only [chart,if_pos u,e,funext q]
    simpa only [chart,if_neg u] using t
  rintro rfl m s i
  refine ⟨orderExact _,?_⟩
  split
  · exact ⟨line (file x.1 m i) (policy x s) s,by simp [chart, *],fun _ => rfl⟩
  simp [chart, *]

def test (x w : Version) := rules.all fun m => sides.all fun s =>
  (options (bank x.1)).all fun i =>
    compareLines (file x.1 m i) (file w.1 m i) (policy x s) (policy w s) s

theorem testExact (x w : Version) (eq : bank x.1 = bank w.1) :
    test x w = true ↔ chart x = chart w := by
  simp only [test,List.all_eq_true,compareLinesExact]
  constructor
  · intro h
    funext m s i
    by_cases u : i ∈ options (bank x.1)
    · have k := h m (by cases m <;> simp [rules]) s (by cases s <;> simp [sides]) i u
      simp only [chart,← eq,if_pos u,k]
    simp only [chart,← eq,if_neg u]
  intro h m _ s _ i u
  simpa only [chart,← eq,if_pos u,Option.some.injEq] using congrFun (congrFun (congrFun h m) s) i

end Obligations.Audit.BookQueuePeriods
