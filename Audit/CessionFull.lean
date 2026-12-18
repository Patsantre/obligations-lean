import Audit.CessionFamily
import Audit.CessionAttachment

/-! Для конкретного семейства исход возможен только если он получен
с помощью полной книги. Допустимость по-прежнему проверяется на журнале. -/
namespace Obligations.Audit.Cession
open AssignedSetoff (Reading)
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

theorem replay_ok (a : Input) (t : Trace) :
    replay a = .ok t ↔ ∃ p, run a = .ok p ∧ traceOf a p = t := by
  unfold replay
  cases run a <;> simp [Except.map]

theorem full_total (a : Input) (h : Concrete a) (w : Bool) :
    ∃ p, run (complete a w) = .ok p ∧
      traceOf (complete a w) p = expect a (result a w) := by
  apply (replay_ok ..).mp
  rw [replay_exact _ (complete_concrete a h w),completed_expected a h.1]

theorem raw_exact (a : Input) (h : Concrete a) (w : Bool) (p : Raw)
    (ok : run (complete a w) = .ok p) :
    traceOf (complete a w) p = expect a (result a w) := by
  obtain ⟨q,runQ,t⟩ := full_total a h w
  cases Except.ok.inj (ok.symm.trans runQ)
  exact t

/-- Значения берутся из assess на том же деле. Версия w общая для всех выводов. -/
def fullModel : Consistency.Model Journal Reading Rule Question Nat Totals :=
  {model with admissible := Concrete, possible := fun a z =>
    ∃ w p, run (complete a w) = .ok p ∧ totals (complete a w) p = z}

theorem full_iff (a : Input) (h : Concrete a) (z : Totals) :
    fullModel.possible a z ↔ model.possible a z := by
  constructor
  · rintro ⟨w,p,ok,rfl⟩
    exact ⟨w,(exact_ledger a h.1 w _).mpr (congrArg Trace.sums (raw_exact a h w p ok))⟩
  · rintro ⟨w,hz⟩
    obtain ⟨p,ok,t⟩ := full_total a h w
    rw [(exact_ledger a h.1 _ _).mp hz]
    exact ⟨w,p,ok,congrArg Trace.sums t⟩

theorem full_joint : Consistency.JointlyRealizable fullModel := by
  intro a h
  obtain ⟨z,p,all⟩ := joint a h.1
  exact ⟨z,(full_iff a h z).mpr p,all⟩

theorem full_compatible : Consistency.Compatible fullModel :=
  Consistency.joint_implies_compatible fullModel full_joint

theorem full_answers (a : Input) (h : Concrete a) (q : Question) :
    (∃ r n, fullModel.derives a r q n) ↔
      ¬ ∃ z x, fullModel.possible a z ∧ fullModel.possible a x ∧ value z q ≠ value x q := by
  simp only [full_iff a h]
  exact (answered_iff a h.1 q).trans (not_congr (gap_iff a h.1 q))

/-- Проверяем сырой ответ без достраивания. Единственный открытый случай
для суммы помечен недостатком сведений о доставке. -/
theorem unresolved_iff (a : Input) (h : Concrete a) :
    run a = .error (.setoff (.notice .delivery)) ↔ fullModel.gap a .applied := by
  have e := replay_exact a h
  unfold replay expected at e
  change _ ↔ (result a false).applied ≠ (result a true).applied
  cases runEq : run a <;> rw [runEq] at e <;>
    split at e <;> simp_all [Except.map]

theorem resolved (a : Input) (h : Concrete a) (closed : ¬ fullModel.gap a .applied) :
    ∃ p, run a = .ok p ∧ traceOf a p = expect a (result a false) ∧
      ∀ z, fullModel.possible a z ↔ z = totals a p := by
  have same : (result a false).applied = (result a true).applied :=
    Classical.byContradiction closed
  have eq := replay_exact a h
  rw [expected,if_pos same] at eq
  obtain ⟨p,ok,t⟩ := (replay_ok ..).mp eq
  refine ⟨p,ok,t,?_⟩
  intro z
  have observed : totals a p = result a false := congrArg Trace.sums t
  rw [observed,full_iff a h]
  constructor
  · rintro ⟨w,l⟩
    rw [(exact_ledger a h.1 _ _).mp l]
    cases w
    · rfl
    · exact ((same_amount a false true).mp same).symm
  · rintro rfl
    exact ⟨false,(exact_ledger a h.1 _ _).mpr rfl⟩

theorem full_invariants (a : Input) (h : Concrete a) (w : Bool) (p : Raw)
    (ok : run (complete a w) = .ok p) :
    let z := totals (complete a w) p
    Attached (complete a w) p ∧
    a.history.paid + z.old + z.new + z.applied = a.history.face ∧
    z.active + z.applied = a.history.counter ∧ z.applied ≤ a.history.cap ∧
    SetoffPostingConsistency.volume offsetId p.2.ledger.book.records = 2 * z.applied ∧
    (∀ side i, Setoff.Match.unitCount p.2.ledger.entries side i ≤ 1) ∧
    (∀ m ∈ p.2.ledger.entries, SetoffPostingConsistency.UnitsExcluded p.2.ledger m ∧
      ∀ i, m.passivePart.has i = true →
        a.history.paid ≤ i ∧ i < a.history.paid + z.transferred ∧ i < a.history.face) := by
  have admiss := (complete_concrete a h w).1
  have t := raw_exact a h w p ok
  have eq : totals (complete a w) p = result a w := congrArg Trace.sums t
  have rows : p.2.ledger.entries = postings a (result a w).applied := congrArg Trace.rows t
  have balance := (realizes a h.1 w).balance
  rw [← eq] at balance
  obtain ⟨twice,closed⟩ := protected_units _ admiss _ ok
  refine ⟨identified _ admiss _ ok,balance.1,balance.2.1,balance.2.2,twice,?_,?_⟩
  · rw [rows]
    exact unique_post a _
  · intro m mem
    refine ⟨closed m mem,?_⟩
    rw [rows] at mem
    rw [eq]
    exact assigned_only a h.1 w m mem

/-- Все 20 профилей действительно допустимы, в том числе профили с неполными
сведениями. Непустота области здесь не опирается на модель результата. -/
theorem sample_concrete (p : Pattern) (r : Reading) (b : Option Bool) :
    Concrete (sample p r b) := by
  refine ⟨?_,p,rfl⟩
  cases p with
  | timing d s => cases d <;> constructor <;> first | rfl | (simp [sample,Pattern.entry,atCut] <;> decide)
  | clause k => cases k <;> constructor <;> first | rfl | (simp [sample,Pattern.entry,atCut] <;> decide)
  | volume m => cases m <;> constructor <;> first | rfl | (simp [sample,Pattern.entry,atCut] <;> decide)

theorem two_answers_on_book (a : Input) (h : Concrete a) (closed : ¬ fullModel.gap a .applied) :
    ∃ p, run a = .ok p ∧ fullModel.derives a .available .applied p.2.applied ∧
      fullModel.derives a .maximum .applied p.2.applied ∧
      (∀ z, fullModel.possible a z → z.applied = p.2.applied) := by
  obtain ⟨p,ok,t,all⟩ := resolved a h closed
  have e : p.2.applied = (result a false).applied := congrArg (fun x => x.sums.applied) t
  obtain ⟨byRoom,byMax⟩ := two_derivations a h.1 closed
  refine ⟨p,ok,e.symm ▸ byRoom,e.symm ▸ byMax,?_⟩
  intro z hz
  rw [(all z).mp hz]
  rfl

/-- Точная граница расхождения на одних фактах и при одной версии вручения.
Меняется исключительно чтение с. 321–322. -/
theorem reading_split (a : Input) (h : Admissible a) (w : Bool) :
    (result {a with reading := .sarbash2016} w).applied ≠
        (result {a with reading := .inclusive322} w).applied ↔
      received a w = true ∧ a.history.sender ≠ .other ∧
        a.history.arisen = 10 ∧ permitted a.history = true ∧ 0 < a.history.cap := by
  have pos := h.positive
  have act := h.active
  have same (r : Reading) : received {a with reading := r} w = received a w := rfl
  simp only [result,settle,limits,eligibleUnits,same,boundary,grant]
  cases received a w
  · simp
  by_cases sender : a.history.sender = .other
  · simp [sender]
  cases g : permitted a.history <;>
    simp [sender,g,inTime,room,Setoff.availableAmount,Setoff.portionUnits,Option.elim] <;>
    split <;> (try split) <;> omega

/-- Для выбранного требования до востребования обе ветви дают одинаковые суммы.
Указанный срок проверяется отдельной парой опытов. -/
theorem demand_readings (a : Input) (w : Bool) :
    result {a with reading := .inclusive322} w = result {a with reading := .plenum54} w := rfl

def pendingInput (seen : Nat) : Input :=
  atCut {arisen := 10,learned := day 21} .sarbash2016 seen

theorem pending_concrete (seen : Nat) (late : 20 ≤ seen) : Concrete (pendingInput seen) := by
  have clock : (day seen).before (day 20) = false := by
    simp [day,Surety.Moment.before,Nat.not_lt.mpr late]
  exact ⟨⟨rfl,clock,rfl,(by decide : 0 < 10),(by decide : 0 < 60),
      (by decide : 10 + 60 < 100),(by decide : 0 < 50),
      (by decide : 1 ≤ 10),(by decide : 10 ≤ 13)⟩,.timing .same .old,rfl⟩

theorem alternatives (a : Input) (h : Concrete a) (z : Totals) :
    fullModel.possible a z ↔ z = result a false ∨ z = result a true := by
  rw [full_iff a h]
  constructor
  · rintro ⟨w,p⟩
    have e := (exact_ledger a h.1 w z).mp p
    cases w
    · exact Or.inl e
    · exact Or.inr e
  · rintro (e | e)
    · exact ⟨false,(exact_ledger a h.1 _ _).mpr e⟩
    · exact ⟨true,(exact_ledger a h.1 _ _).mpr e⟩

/-- Две целые ведомости. Нельзя собрать третью из остатков разных версий. -/
theorem hidden_receipt (z : Totals) :
    fullModel.possible (pendingInput 20) z ↔
      z = ⟨true,60,40,30,20,10⟩ ∨ z = ⟨true,60,0,30,60,50⟩ := by
  exact alternatives _ (pending_concrete 20 (by decide)) z

theorem no_mixing :
    ¬ fullModel.possible (pendingInput 20) ⟨true,60,40,30,60,10⟩ := by
  rw [hidden_receipt]
  decide

theorem receipt_revealed (z : Totals) :
    fullModel.possible (pendingInput 21) z ↔ z = ⟨true,60,0,30,60,50⟩ := by
  rw [alternatives _ (pending_concrete 21 (by decide))]
  change (z = ⟨true,60,0,30,60,50⟩ ∨ z = ⟨true,60,0,30,60,50⟩) ↔ _
  simp

end Obligations.Audit.Cession
