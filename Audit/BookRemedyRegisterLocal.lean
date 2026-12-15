import Audit.BookRepairPaired
import Audit.BookRemediesTests
namespace Obligations.Audit.BookRemedyRegister
open Consistency Composition ChoiceOfPerformance BookRemedies BookFill BookFill.ChargeTests
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

abbrev Mail := List (Notice Goods)

/-- Проверка фиксации предмета. При отсутствии выбора проверяем недоступный
в охранительном отношении вариант deliver. Это не дополнительное сообщение. -/
def question (ns : Mail) := declaration remedies .awaitingChoice (.choiceBy .creditor)
  ((required .defective ns).getD .deliver)

theorem buyerList (ns : Mail) (g : Goods) :
    required .defective ns = some g ↔
    ∃ pre n post, ns = pre ++ n :: post ∧ (∀ m ∈ pre, ¬ eligible remedies m) ∧
      n.item = g ∧ required .defective [n] = some g := by
  change first remedies ns = some g ↔ _
  rw [first_exact]
  constructor
  · rintro ⟨pre,⟨actor,item,delivered⟩,post,e,h,d,rfl,fix⟩
    obtain ⟨who,allowed⟩ := (timelyChoice_iff ..).mp fix
    refine ⟨pre,_,post,e,h,rfl,(buyer_exact ..).mpr ⟨d,who,?_⟩⟩
    cases item <;> first | decide | exact False.elim (allowed rfl)
  rintro ⟨pre,⟨actor,item,delivered⟩,post,e,h,rfl,single⟩
  obtain ⟨d,who,allowed⟩ := (buyer_exact ..).mp single
  refine ⟨pre,_,post,e,h,d,rfl,(timelyChoice_iff ..).mpr ⟨who,?_⟩⟩
  change item ≠ .deliver
  rcases allowed with rfl|rfl|rfl <;> decide

theorem selected (ns : Mail) (o : Option Goods)
    (h : Witness (ChoiceConsistency.alternative Goods) (question ns) o) :
    o = required .defective ns := by
  unfold question at h
  cases e : required .defective ns with
  | some g =>
    rw [e] at h
    obtain ⟨_,n,_,_,_,_,single⟩ := (buyerList ns g).mp e
    have ok := (registry remedies [n] g single).1
    exact h.2 true () (some g) ⟨.inTime ok,rfl⟩
  | none =>
    rw [e] at h
    refine h.2 false () none ⟨?_,rfl⟩
    intro fix
    exact ((timelyChoice_iff remedies .creditor .deliver).mp fix).2 rfl

/-- Отдельная временная шкала подряда. Числа для проверки заимствованы
из тестового календаря. Срез предшествует предложению замены. -/
def idle : Assessment (ChoiceConsistency.Inaction Work) Unit :=
  ⟨⟨terms,BookElection.period repair.file,{},BookElection.limit repair.file⟩,
    ⟨repair.file.requested,0⟩,⟨repair.file.requested,0⟩,()⟩

theorem principal (o : Option (Content Work))
    (h : Witness (ChoiceConsistency.facultative Work) idle o) :
    o = some (.perform .correct) := by
  apply (h.2 true terms.main true ?_).mp rfl
  exact iff_of_true rfl ⟨BookElection.late repair.file,rfl,rfl⟩

def later (f : File) (o : Option (Content Work)) (a : Account) :=
  (∀ x, o = some x ↔ demand f x) ∧ o ≠ some (.perform .redo) ∧
  (a.accept = true ↔ offered f) ∧
  (offered f → a.lossDue = some (f.loss - f.paid) ∧ a.credited = min f.paid f.loss ∧
    a.credited + a.lossDue.getD 0 = f.loss) ∧
  (¬ offered f → a.lossDue = none ∧ a.credited = 0)

theorem contractor (f : File) (claim : f.claimForCorrection = true)
    (o : Option (Content Work)) (h : Witness (ChoiceConsistency.facultative Work) idle o) :
    later f o (account f) := by
  have main : ∀ x, o = some x ↔ demand f x := by
    intro x
    rw [principal o h]
    simp [demand,claim,DemandUnder320_1,terms,eq_comm]
  exact ⟨main,fun e => never_compel f ((main _).mp e),account_exact f,conserved f,no_posting f⟩

end Obligations.Audit.BookRemedyRegister
