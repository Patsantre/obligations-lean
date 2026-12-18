import Audit.CessionRules

/-! Совместная реализация для произвольных сумм внутри одной схемы журнала.
Каждое неизвестное вручение получает одно значение на всё дело. -/
namespace Obligations.Audit.Cession
open ClaimTransfer
open AssignedSetoff (Reading)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

structure Limits where
  compliant : Bool
  grant : Nat
  active : Nat
  deriving DecidableEq, Repr

/-- Две проверки главы 4, титул, объём и дата допустимости встречного требования.
В этой проекции до уступки есть только один надлежащий платёж. -/
def inferLimits (a : Input) (w : Bool) : Option Limits := do
  let j := a.history
  let v ← ((admission a).review a.cut).toOption
  let title ← ((reviewedMove j v).atTime (remainder j) (terms j) a.cut).toOption
  let part ← ((admission a).ledger.scope.divide (remainder j).quantity true
    (proposal j).consented).toOption
  let date ← (((letter j (some (received a w))).state (proposal j) a.cut).map stamp).toOption
  let n ← (activeAmount a a.reading date).toOption
  return ⟨v.approvalsAndCovenantsMet,if title.passes then part.assigned else 0,n⟩

def limits (a : Input) (w : Bool) : Limits :=
  let j := a.history
  ⟨compliant j,grant j,eligibleUnits j a.reading (received a w)⟩

theorem limits_total (a : Input) (h : Admissible a) (w : Bool) :
    inferLimits a w = some (limits a w) := by
  have req := requirements_exact a h _ (review_exact a h)
  simp only [inferLimits,review_exact a h,division_exact a h,letter_exact a h,
    Except.toOption,bind,Option.bind,title_exact a h,eligible_exact a h,req]
  simp only [limits,grant]
  cases permitted a.history <;> rfl

/-- Ограничения на один исход. Размер зачёта определяется максимумом,
остатки — независимыми равенствами без усечённого вычитания. -/
structure Ledger (j : Journal) (l : Limits) (z : Totals) : Prop where
  conditions : z.compliant = l.compliant
  title : z.transferred = l.grant
  maximal : Maximal l.active l.grant j.cap z.applied
  retained : j.paid + z.old + z.transferred = j.face
  passive : z.new + z.applied = z.transferred
  active : z.active + z.applied = j.counter

def settle (j : Journal) (l : Limits) : Totals :=
  let u := room j.paid l.active l.grant j.cap
  ⟨l.compliant,l.grant,u,j.face-j.paid-l.grant,l.grant-u,j.counter-u⟩

def result (a : Input) (w : Bool) : Totals := settle a.history (limits a w)

theorem in_bounds (a : Input) (h : Admissible a) (w : Bool) :
    a.history.paid + (limits a w).grant ≤ a.history.face ∧
    (limits a w).active ≤ a.history.counter := by
  have := h.part
  simp only [limits,grant,eligibleUnits]
  constructor <;> split <;> omega

theorem realizes (a : Input) (h : Admissible a) (w : Bool) :
    Ledger a.history (limits a w) (result a w) := by
  have m := (room_iff a.history.paid (limits a w).active (limits a w).grant
    a.history.cap _).mp rfl
  obtain ⟨gp,ac⟩ := in_bounds a h w
  refine ⟨rfl,rfl,m,?_,?_,?_⟩
  all_goals simp only [result,settle]
  all_goals unfold Maximal at m
  all_goals omega

theorem Ledger.unique {j : Journal} {l : Limits} {z : Totals}
    (hz : Ledger j l z) : z = settle j l := by
  have m := (room_iff j.paid _ _ _ _).mpr hz.maximal
  obtain ⟨c,t,_,p,q,k⟩ := hz
  cases z
  simp only [settle,Totals.mk.injEq] at *
  exact ⟨c,t,m,by omega,by omega,by omega⟩

theorem Ledger.balance {j : Journal} {l : Limits} {z : Totals}
    (hz : Ledger j l z) :
    j.paid + z.old + z.new + z.applied = j.face ∧
    z.active + z.applied = j.counter ∧ z.applied ≤ j.cap := by
  obtain ⟨_,_,⟨_,_,cap,_⟩,p,q,k⟩ := hz
  omega

def PossibleAt (a : Input) (w : Bool) (z : Totals) :=
  ∃ l, inferLimits a w = some l ∧ Ledger a.history l z

theorem exact_ledger (a : Input) (h : Admissible a) (w : Bool) (z : Totals) :
    PossibleAt a w z ↔ z = result a w := by
  constructor
  · rintro ⟨l,e,hz⟩
    rw [limits_total a h] at e
    cases Option.some.inj e
    exact hz.unique
  · rintro rfl
    exact ⟨_,limits_total a h w,realizes a h w⟩

inductive Question where
  | conditions | transferred | applied | old | new | active
  deriving DecidableEq, Repr

def value (z : Totals) : Question → Nat
  | .conditions => z.compliant.toNat
  | .transferred => z.transferred
  | .applied => z.applied
  | .old => z.old
  | .new => z.new
  | .active => z.active

inductive Rule where
  | approval | transfer | time | available | maximum | accounts

/-- Для одной и той же суммы доступны разные независимые пути вывода.
В частности, доступная сумма не вычисляется из итоговых остатков. -/
inductive Concludes (j : Journal) (l : Limits) : Rule → Question → Nat → Prop where
  | approval : Concludes j l .approval .conditions l.compliant.toNat
  | transfer : Concludes j l .transfer .transferred l.grant
  | noTitle (stop : l.grant = 0) : Concludes j l .transfer .applied 0
  | noTime (stop : l.active = 0) : Concludes j l .time .applied 0
  | available : Concludes j l .available .applied (room j.paid l.active l.grant j.cap)
  | maximum (u) (m : Maximal l.active l.grant j.cap u) : Concludes j l .maximum .applied u
  | accounts (z) (hz : Ledger j l z) (q) : Concludes j l .accounts q (value z q)

theorem Concludes.sound {j : Journal} {l : Limits} {r : Rule} {q : Question} {n : Nat}
    {z : Totals} (hz : Ledger j l z) (hn : Concludes j l r q n) : value z q = n := by
  have max := hz.maximal
  have calcEq := (room_iff j.paid _ _ _ _).mpr max
  unfold Maximal at max
  cases hn with
  | approval => rw [value,hz.conditions]
  | transfer => exact hz.title
  | noTime stop | noTitle stop => change z.applied = 0; omega
  | available => exact calcEq
  | maximum n m => exact calcEq.trans ((room_iff j.paid _ _ _ _).mpr m).symm
  | accounts x hx q => rw [hz.unique,hx.unique]

def Open (a : Input) (q : Question) : Prop :=
  value (result a false) q ≠ value (result a true) q

/-- Вывод категоричен лишь тогда, когда он следует при любом заполнении
отсутствующего свидетельства. Выбор w в possible один для всех вопросов. -/
def model : Consistency.Model Journal Reading Rule Question Nat Totals where
  admissible := Admissible
  possible a z := ∃ w, PossibleAt a w z
  derives a r q n := ∀ w, ∃ l, inferLimits a w = some l ∧ Concludes a.history l r q n
  satisfies z q n := value z q = n
  gap := Open

theorem all_outcomes (a : Input) (z : Totals) (p : model.possible a z) :
    ∀ r q n, model.derives a r q n → model.satisfies z q n := by
  obtain ⟨w,l,eq,hz⟩ := p
  intro r q n f
  obtain ⟨k,eq',f'⟩ := f w
  cases Option.some.inj (eq.symm.trans eq')
  exact Concludes.sound hz f'

theorem joint : Consistency.JointlyRealizable model := by
  intro a h
  have p : model.possible a (result a false) := ⟨false,(exact_ledger a h _ _).mpr rfl⟩
  exact ⟨_,p,all_outcomes a _ p⟩

theorem compatible : Consistency.Compatible model := Consistency.joint_implies_compatible _ joint

theorem agree (a : Input) (h : Admissible a) (r s : Rule) (q : Question) (n k : Nat)
    (f : model.derives a r q n) (g : model.derives a s q k) : n = k := by
  obtain ⟨_,_,p,t⟩ := compatible a h r s q n k f g
  exact Eq.trans (Eq.symm p) t

theorem gap_iff (a : Input) (h : Admissible a) (q : Question) :
    model.gap a q ↔ ∃ z x, model.possible a z ∧ model.possible a x ∧ value z q ≠ value x q := by
  constructor
  · intro e
    exact ⟨_,_,⟨false,(exact_ledger a h _ _).mpr rfl⟩,⟨true,(exact_ledger a h _ _).mpr rfl⟩,e⟩
  · rintro ⟨z,x,⟨w,p⟩,⟨t,l⟩,d⟩
    rw [(exact_ledger a h _ _).mp p,(exact_ledger a h _ _).mp l] at d
    cases w <;> cases t <;> first | exact d | exact Ne.symm d | exact (d rfl).elim

/-- Исключает пустую совместимость. Для каждого закрытого вопроса имеется вывод,
а для каждого открытого нет категорического ответа ни по одному правилу. -/
theorem answered_iff (a : Input) (h : Admissible a) (q : Question) :
    (∃ r n, model.derives a r q n) ↔ ¬ model.gap a q := by
  constructor
  · rintro ⟨r,n,f⟩ e
    obtain ⟨z,x,p,l,d⟩ := (gap_iff a h q).mp e
    exact d (Eq.trans (all_outcomes a z p r q n f) (Eq.symm (all_outcomes a x l r q n f)))
  · intro closed
    have e : value (result a false) q = value (result a true) q :=
      Classical.byContradiction closed
    refine ⟨.accounts,value (result a false) q,?_⟩
    intro w
    refine ⟨_,limits_total a h w,?_⟩
    cases w
    · exact .accounts _ (realizes a h false) q
    · rw [e]
      exact .accounts _ (realizes a h true) q
end Obligations.Audit.Cession
