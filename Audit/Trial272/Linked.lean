import Audit.Trial272.Priority
import Audit.Trial272.Fit
import Audit.Trial272.Exchange

/-!
Два вывода по одному требованию. Проверяем именно совпадение ответов.
В первом примере связываются возврат 100 в гл. 1 и делимость в гл. 2.
Во втором допустимый иск продавца сопоставляется с защитой покупателя по тому же журналу.
-/
namespace Obligations.Audit.Trial272.Linked
set_option maxHeartbeats 5000000
set_option maxRecDepth 12288

namespace Return
open Consistency Composition PartialPerformanceConsistency BookTerms

/-- Долг 100 от 10 к 20, предложено q. Обычай разрешает часть при c.
Других источников допуска нет, специальное регулирование не вытесняет общее. -/
def earlier (q : Nat) (c : Bool) : Input := hearing Priority.P005.docketKey [0,0,q,bit c] 20 20 0

def withObject (x y q : Nat) (c : Bool) : Input :=
  hearing Terms.P023.docketKey [x,y,q,bit c] 20 20 0

def common (x y q : Nat) (c : Bool) : Prop :=
  let e := withObject x y q c
  let a := Fit.Part.facts e
  ∃ o, Witness partialOffer a o ∧ Witness partialOffer (restricted (Fit.Part.which e) a) o

def simple (q : Nat) (c : Bool) :=
  let row := (Priority.P005.actual (earlier q c)).getD 0 []
  (row.getD 1 0 + 2 * row.getD 2 0, row.getD 3 0)

def narrow (x y q : Nat) (c : Bool) :=
  let row := (Terms.P023.actual (withObject x y q c)).getD 0 []
  (row.getD 1 0, row.getD 3 0)

theorem criterion (x y q : Nat) (c : Bool) :
    common x y q c ↔ division (on x) (on y) = .divisible ∨ ¬(0 < q ∧ q < 100) := by
  have va : partialOffer.admissible (Fit.Part.facts (withObject x y q c)) := rfl
  unfold common
  dsimp only
  rw [joint_part _ _ va]
  change _ ∨ ¬ ((¬False ∧ ¬False) ∧ (0 < q ∧ q < 100)) ↔ _
  simp only [not_false_eq_true,true_and]
  rfl

theorem amounts (x y q : Nat) (c : Bool) :
    simple q c = narrow x y q c ↔ common x y q c := by
  rw [criterion]
  have active : Priority.activeGeneral .enrichment false false = true := by rfl
  have simpleQty : simple q c =
      if 0 < q ∧ q < 100 then (1 + bit c, q * bit c) else (0,0) := by
    have cond : (decide (0 < q) && decide (q < 100)) = decide (0 < q ∧ q < 100) := by simp
    cases c <;> by_cases t : 0 < q ∧ q < 100 <;>
      simp [simple,Priority.P005.actual,earlier,hearing,one,active,
        Bool.and_assoc,cond,bit,on,Bool.toNat,t]
  rw [simpleQty]
  cases c <;> by_cases t : 0 < q ∧ q < 100 <;>
    by_cases eq : division (on x) (on y) = .divisible <;>
    simp [narrow,Terms.P023.actual,withObject,hearing,one,bit,Bool.toNat,eq,t]

/-- При единице из 100 замена только делимости меняет совместимость.
Для нулевой передачи обе схемы за пределами предложения части. -/
theorem minimal (c : Bool) :
    common 0 0 0 c ∧ ¬ common 0 0 1 c ∧ common 1 0 1 c ∧ common 0 0 100 c := by
  simp only [criterion]
  decide

end Return

namespace Supply
open ReciprocalPerformance BookSynallagma

def normal := BookSynallagma.rules .proportional
def withheld (j : Journal) := min (remaining sale j .customer 2) (uncovered sale j 2)
def collectible (j : Journal) := delivered sale j 2 - paid sale j 2
def notice (k : Nat) : Declaration := ⟨.suspend,.received 2,k,none⟩

/-- Та же продажа четырёх вещей по 10 между 0 и 1 во всех расчётах.
Сумма в письме проверяется относительно фактической передачи и оплаты. -/
def agrees (j : Journal) (x y : Nat) : Prop :=
  protection sale normal j .customer .suspend none 2 = .ok ⟨x,.unnecessary⟩ ∧
  remaining sale j .customer 2 = x+y ∧
  ∀ q, pass sale normal j 2 .provider q ↔ 0 < q ∧ q ≤ y

theorem bill (j : Journal) (x y : Nat) :
    agrees j x y ↔ x = withheld j ∧ y = collectible j := by
  have late : late sale normal j 2 .provider := ⟨⟨1,1,by decide⟩,rfl,by decide⟩
  have due : mature sale normal j 2 .customer := ⟨⟨1,1,by decide⟩,rfl,by decide⟩
  have eq : remaining sale j .customer 2 = withheld j + collectible j := partition ..
  have prot : protection sale normal j .customer .suspend none 2 =
      .ok ⟨withheld j,.unnecessary⟩ := shield sale normal j 2 _ rfl late rfl
  constructor
  · rintro ⟨p,b,_⟩
    rw [prot] at p
    cases p
    exact ⟨rfl,Nat.add_left_cancel (b.symm.trans eq)⟩
  rintro ⟨rfl,rfl⟩
  refine ⟨prot,eq,?_⟩
  intro q
  rw [provider sale normal j 2 q rfl due rfl]
  unfold collectible
  omega

theorem singleBill (j : Journal) :
    (∃ x y, agrees j x y) ∧
    ∀ x y u v, agrees j x y → agrees j u v → x = u ∧ y = v := by
  refine ⟨⟨_,_,(bill j ..).mpr ⟨rfl,rfl⟩⟩,?_⟩
  intro x y u v h k
  rw [bill] at h k
  exact ⟨h.1.trans k.1.symm,h.2.trans k.2.symm⟩

theorem initial (j : Journal) (k : Nat) (pos : 0 < k) (ok : k ≤ withheld j) :
    protection sale normal j .customer .suspend none 2 (some k) = .ok ⟨k,.unnecessary⟩ := by
  have bound : k ≤ remaining sale j .customer 2 := Nat.le_trans ok (Nat.min_le_left ..)
  have missing : k ≤ remaining sale j .provider 2 * sale.unitPrice := Nat.le_trans ok (Nat.min_le_right ..)
  have nonzero : remaining sale j .provider 2 ≠ 0 := by
    intro he
    rw [he,Nat.zero_mul] at missing
    omega
  have own : min (remaining sale j .customer 2) k = k := Nat.min_eq_right bound
  have win : (normal.deadline .provider).period sale j .provider normal.calendar 2 =
      .ok (.determined ⟨1,1,by decide⟩) := rfl
  simp [protection,show normal.relation = .exchange from rfl,Side.other,win,
    show normal.scope .customer .suspend = .proportional from rfl,bind,Except.bind,pure,Except.pure,
    Except.mapError,nonzero,own,Option.elim,Nat.ne_of_gt pos]
  split
  · rename_i bad
    exact False.elim (nonzero bad)
  split
  · rename_i reason eq
    change (if k ≤ remaining sale j .provider 2 * sale.unitPrice then Except.ok k
      else Except.ok (remaining sale j .provider 2 * sale.unitPrice) : Except Issue Nat) = .error reason at eq
    rw [if_pos missing] at eq
    contradiction
  rename_i v eq
  change (if k ≤ remaining sale j .provider 2 * sale.unitPrice then Except.ok k
    else Except.ok (remaining sale j .provider 2 * sale.unitPrice) : Except Issue Nat) = .ok v at eq
  rw [if_pos missing] at eq
  cases eq
  rfl

theorem notified (j : Journal) (k : Nat) (pos : 0 < k) (ok : k ≤ withheld j) :
    effect sale normal j 2 .provider (some (notice k)) = .ok k := by
  have same := initial j k pos ok
  simp [effect,notice,Side.other,exercised,UnilateralExercise.Delivery.day,bind,Except.bind,pure,Except.pure,
    Nat.ne_of_gt pos,same]

/-- После действительного частичного приостановления меняется возможное основание
отказа в иске. При обычном порядке максимум требования остаётся тем же. -/
theorem unchanged (j : Journal) (k : Nat) (pos : 0 < k) (ok : k ≤ withheld j) (q : Nat) :
    pass sale normal j 2 .provider q (some (notice k)) ↔
    pass sale normal j 2 .provider q := by
  have due : mature sale normal j 2 .customer := ⟨⟨1,1,by decide⟩,rfl,by decide⟩
  have eq : remaining sale j .customer 2 = withheld j + collectible j := partition ..
  rw [suit_iff sale normal j 2 .provider q (some (notice k)) rfl due,notified j k pos ok,
    provider sale normal j 2 q rfl due rfl]
  simp only [Side.other,Except.ok.injEq,exists_eq_left',show normal.courtWithoutOwnPerformance .provider = false from rfl,
    Bool.false_eq_true,false_or,Exchange.value]
  unfold collectible delivered paid at *
  omega


theorem from_receipts (g p k : Nat) (pos : 0 < k) (cash : p + k ≤ 40)
    (goods : 10 * g + k ≤ 40) :
    let j := Trial272.Exchange.journal g p
    effect sale normal j 2 .provider (some (notice k)) = .ok k ∧
    ∃ x y, agrees j x y ∧ x + y + p = 40 ∧
      ∀ q, pass sale normal j 2 .provider q (some (notice k)) ↔ 0 < q ∧ q ≤ y := by
  let j := Trial272.Exchange.journal g p
  have left : remaining sale j .customer 2 = 40 - p := by
    change 40 - min 40 (0+p) = _
    omega
  have right : remaining sale j .provider 2 = 4 - g := by
    change 4 - min 4 (0+g) = _
    omega
  have ok : k ≤ withheld j := by
    unfold withheld uncovered
    rw [left,right,show sale.unitPrice = 10 from rfl]
    omega
  have okBill : agrees j (withheld j) (collectible j) := (bill _ _ _).mpr ⟨rfl,rfl⟩
  refine ⟨notified j k pos ok,_,_,okBill,?_,?_⟩
  · have eq := okBill.2.1
    change withheld j + collectible j + p = 40
    omega
  intro q
  exact (unchanged j k pos ok q).trans (okBill.2.2 q)

/-- Вне пределов приостановления проверяем саму обработку заявления.
При нулевом основании уведомление не действует. При положительном,
но недостаточном объёме процедура выдаёт отдельный результат. -/
theorem distinction :
    effect sale normal (Trial272.Exchange.journal 4 10) 2 .provider (some (notice 10)) = .ok 0 ∧
    effect sale normal (Trial272.Exchange.journal 2 35) 2 .provider (some (notice 10)) =
      .error .excessiveDeclaration ∧
    effect sale normal (Trial272.Exchange.journal 2 30) 2 .provider (some (notice 10)) = .ok 10 :=
  ⟨rfl,rfl,rfl⟩
end Supply

end Obligations.Audit.Trial272.Linked
