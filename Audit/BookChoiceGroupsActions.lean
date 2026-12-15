import Audit.BookChoiceGroupsMenu
namespace Obligations.Audit.BookChoiceGroups
open ChoiceOfPerformance BookRemedies Consistency Composition
set_option maxHeartbeats 3000000

abbrev Mail := List (Notice Pick)
structure Case where
  menu : Menu
  person : Holder
  messages : Mail

def clean (n : Nat) : Pick → Bool
  | [] => true
  | i :: xs => decide (i < n ∧ i ∉ xs) && clean n xs

theorem cleanExact (n : Nat) (xs : Pick) :
    clean n xs = true ↔ distinct xs ∧ ∀ i ∈ xs, i < n := by
  induction xs with
  | nil => simp [clean,distinct]
  | cons i xs ih =>
    simp only [clean,distinct,Bool.and_eq_true,decide_eq_true_eq,ih]
    constructor
    · rintro ⟨⟨lt,new⟩,d,b⟩
      refine ⟨⟨new,d⟩,?_⟩
      intro j h
      rcases List.mem_cons.mp h with rfl|m
      · exact lt
      exact b j m
    exact fun ⟨⟨new,d⟩,b⟩ => ⟨⟨b i (by simp),new⟩,d,fun j m => b j (by simp [m])⟩

def encode (m : Menu) (n : Notice Pick) : Notice Pick :=
  ⟨n.actor,codes m.count n.item,n.delivered && clean m.count n.item⟩

def effective (m : Menu) (person : Holder) (n : Notice Pick) :=
  n.delivered = true ∧ n.actor = person ∧ distinct n.item ∧
    (∀ i ∈ n.item, i < m.count) ∧ (codes m.count n.item).length = m.quota

theorem admitted (m : Menu) (person : Holder) (n : Notice Pick) :
    eligible (choices m person) (encode m n) ↔ effective m person n := by
  simp only [eligible,encode,Bool.and_eq_true,cleanExact,choices,allowed,normal,effective]
  exact ⟨fun ⟨⟨d,c,b⟩,p,l,_⟩ => ⟨d,p,c,b,l⟩,fun ⟨d,p,c,b,l⟩ => ⟨⟨d,c,b⟩,p,l,trivial⟩⟩

variable (m : Menu) (person : Holder) (ns : Mail)
def result := first (choices m person) (ns.map (encode m))

theorem head (n : Notice Pick) :
    result m person (n :: ns) = if eligible (choices m person) (encode m n)
      then some (codes m.count n.item) else result m person ns := by
  simp only [result,List.map,first]
  rfl

theorem resultExact (p : Pick) :
    result m person ns = some p ↔
      ∃ pre n post, ns = pre ++ n :: post ∧ (∀ z ∈ pre, ¬ effective m person z) ∧
        effective m person n ∧ codes m.count n.item = p := by
  constructor
  · induction ns with
    | nil => intro h; cases h
    | cons n ns ih =>
      rw [head]
      split
      · intro h
        exact ⟨[],n,ns,rfl,by simp,(admitted ..).mp (by assumption),Option.some.inj h⟩
      intro h
      obtain ⟨pre,b,post,e,none,good,key⟩ := ih h
      refine ⟨n::pre,b,post,by rw [e];rfl,?_,good,key⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl|mem
      · exact mt (admitted ..).mpr (by assumption)
      exact none z mem
  rintro ⟨pre,n,post,rfl,skip,good,rfl⟩
  induction pre with
  | nil =>
    rw [List.nil_append,head,if_pos ((admitted ..).mpr good)]
  | cons z pre ih =>
    rw [List.cons_append,head,if_neg (mt (admitted ..).mp (skip z (by simp)))]
    exact ih fun u h => skip u (by simp [h])

theorem binding (p : Pick) (h : result m person ns = some p) :
    allowed m p ∧ (∀ i ∈ p, i < m.count) ∧ distinct p ∧
    ∀ more, result m person (ns ++ more) = some p := by
  have good : allowed m p := (registry (choices m person) _ p h).1
  refine ⟨good,?_,?_,?_⟩
  · intro i hi
    exact ((member m.count p i).mp (by rwa [good.2])).1
  · exact good.2 ▸ noRepeat m.count p
  intro more
  rw [result,List.map_append]
  exact BookRemedies.binding _ _ _ _ h

variable (c : Case)
def selected := result c.menu c.person c.messages
def question := declaration (choices c.menu c.person) .awaitingChoice (.choiceBy c.person)
  ((selected c).getD [])

theorem readResult (o : Option Pick)
    (h : Witness (ChoiceConsistency.alternative Pick) (question c) o) : o = selected c := by
  unfold question at h
  cases e : selected c with
  | some p =>
    rw [e] at h
    exact h.2 true () (some p) ⟨.inTime (binding _ _ _ p e).1,rfl⟩
  | none =>
    rw [e] at h
    refine h.2 false () none ⟨?_,rfl⟩
    intro fix
    have bad : allowed c.menu [] := ((timelyChoice_iff ..).mp fix).2
    exact Nat.ne_of_lt c.menu.positive bad.1

end Obligations.Audit.BookChoiceGroups
