import B5Blind

/-! P078. Оставляем сведения о событии и об отсутствии в журнале,
включая конфликт. Для узкого вопроса проверяем все полные варианты
после сверки одной пары сведений. Даты заявления и оценки не меняем.
Если отметки противоречат друг другу, порядок их силы не установлен.
При отсутствии обеих отметок не выводим отсутствия события. -/
namespace B5.NoticeEffect
open Obligations Obligations.Audit Trial272
open BookTrigger UnilateralExercise ConditionalPerformance PerformanceTerm
set_option maxRecDepth 32768
set_option maxHeartbeats 22000000

def act (d : Nat) : Notice lease :=
  if d = 0 then ⟨(),.undelivered,true,false⟩ else delivered d

def effect (d cut : Nat) (xs : List Trigger) (fs : List AbsenceFinding) :=
  ∃ k, exercised lease (act d) xs fs 15 cut k

def ready (d cut : Nat) : Prop := 15 ≤ d ∧ d + 2 ≤ cut
instance (d t : Nat) : Decidable (ready d t) := by unfold ready; infer_instance

theorem barred (d cut : Nat) (h : ¬ ready d cut) (xs : List Trigger) (fs : List AbsenceFinding) :
    ¬ effect d cut xs fs := by
  rintro ⟨k,e⟩
  unfold act at e
  split at e
  · exact Details.absentDelivery xs fs cut k e
  · unfold ready at h
    exact Details.earlyOrLate xs fs d cut k (by omega) e

theorem decided (d cut : Nat) (xs : List Trigger) (fs : List AbsenceFinding) :
    effect d cut xs fs ↔ ready d cut ∧ ¬ byDate xs cut 15 ∧ covers fs cut 15 := by
  constructor
  · rintro ⟨k,e⟩
    exact ⟨Classical.byContradiction fun h => barred d cut h xs fs ⟨k,e⟩,
      ((exercise_iff ..).mp e).2.2.2⟩
  · rintro ⟨⟨a,b⟩,x,f⟩
    refine ⟨d+2,(exercise_iff ..).mpr ?_⟩
    rw [act, if_neg (show d ≠ 0 by omega)]
    exact ⟨⟨d,rfl,a⟩,rfl,b,x,f⟩

/-- Истории различаются по вопросу, было ли событие к 15-му.
Либо оно установлено и нет справки о его отсутствии, либо принято
отрицательное заключение и нет установленного события. -/
def Established (occurs : Bool) (cut : Nat) (xs : List Trigger) (fs : List AbsenceFinding) :=
  if occurs then byDate xs cut 15 ∧ ¬ covers fs cut 15
  else ¬ byDate xs cut 15 ∧ covers fs cut 15

theorem witness (cut : Nat) (h : 20 ≤ cut) (o : Bool) :
    ∃ xs fs, Established o cut xs fs := by
  cases o
  · let f : AbsenceFinding := ⟨20,15,by decide⟩
    refine ⟨[],[f],?_⟩
    change ¬ byDate [] cut 15 ∧ covers [f] cut 15
    exact ⟨(fun ⟨_,m,_⟩ => by cases m),⟨f,by simp,h,Nat.le_refl 15⟩⟩
  · let a : Trigger := ⟨some 13,none⟩
    have q : a.dateAsOf cut = some 13 := by
      change (if 13 ≤ cut then some 13 else none) = some 13
      exact if_pos (by omega)
    refine ⟨[a],[],?_⟩
    change byDate [a] cut 15 ∧ ¬ covers [] cut 15
    exact ⟨⟨a,by simp,13,q,by decide⟩,fun ⟨_,m,_⟩ => by cases m⟩

/-- Доказана достаточность одной временной преграды для отсутствия
эффекта и её необходимость при неопределённости о событии. -/
theorem bothPossible (d cut : Nat) (h : 20 ≤ cut) :
    (∀ o xs fs, Established o cut xs fs → ¬ effect d cut xs fs) ↔ ¬ ready d cut := by
  constructor
  · intro no pass
    obtain ⟨xs,fs,ne⟩ := witness cut h false
    exact no false xs fs ne ((decided ..).mpr ⟨pass,ne⟩)
  · exact fun neg _ xs fs _ => barred d cut neg xs fs

theorem differ (d cut : Nat) (h : 20 ≤ cut) (pass : ready d cut) :
    (∃ xs fs, Established false cut xs fs ∧ effect d cut xs fs) ∧
    (∃ xs fs, Established true cut xs fs ∧ ¬ effect d cut xs fs) := by
  obtain ⟨a,b,e⟩ := witness cut h false
  obtain ⟨c,f,g⟩ := witness cut h true
  have occurred : byDate c cut 15 := (show byDate c cut 15 ∧ ¬ covers f cut 15 from g).1
  exact ⟨⟨a,b,e,(decided ..).mpr ⟨pass,e⟩⟩,
         ⟨c,f,g,fun res => ((decided ..).mp res).2.1 occurred⟩⟩

/-- 0 вопрос открыт, 1 эффекта нет, 2 эффект есть. -/
def ask (d cut event attested : Nat) : Nat :=
  if ¬ ready d cut then 1 else if event == attested then 0 else if event == 1 then 1 else 2

theorem openCriterion (d cut o f : Nat) (lack : o = f) (h : 20 ≤ cut) :
    ask d cut o f = 1 ↔ (∀ e xs fs, Established e cut xs fs → ¬ effect d cut xs fs) := by
  rw [bothPossible d cut h]
  simp [ask,lack]

theorem closedCriterion (d cut : Nat) (o : Bool) (xs : List Trigger) (fs : List AbsenceFinding)
    (actual : Established o cut xs fs) :
    ask d cut (bit o) (bit (!o)) = 2 ↔ effect d cut xs fs := by
  rw [decided]
  cases o
  · have a : ¬ byDate xs cut 15 ∧ covers fs cut 15 := actual
    simp [ask,bit,a.1,a.2]
  · have a : byDate xs cut 15 ∧ ¬ covers fs cut 15 := actual
    simp [ask,bit,a.1]

def file (c k d o f : Nat) := hearing Exchange.P078.docketKey [d,o,f] c k 0
def probe : Vector → Outcomes
  | [c,k,d,o,f] =>
    let record := fun x y =>
      let v := file c k d x y
      Exchange.P078.actual v ++ Exchange.P078.separate v
    [[ask d c o f,bit (decide (ready d c))]] ++ record o f ++ record 1 0 ++ record 0 1
  | _ => []
theorem axis :
    ask 0 23 1 1 = 1 ∧ ask 14 23 0 0 = 1 ∧
    ask 21 22 1 1 = 1 ∧ ask 21 23 1 1 = 0 ∧ ask 21 23 0 1 = 2 := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end B5.NoticeEffect
