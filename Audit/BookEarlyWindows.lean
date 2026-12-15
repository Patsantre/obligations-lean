import Audit.InstallmentTender
namespace Obligations.Audit.BookEarly
open Consistency Composition

open PaymentAllocation RecipientPayment SplitTransferAccrual InstallmentTender TimingOfSale
variable {K P I : Type} {s : Sales K P I}

/-- Отдельная реконструкция графика с периодами. Очередность частей
по началу периода совпадает с очередностью по концу. -/
structure Starts where
  first : Side → Nat → Nat
  ordered : ∀ i d, first i d ≤ d
  monotone : ∀ i x y, x ≤ y → first i x ≤ first i y

def point : Starts := ⟨fun _ d => d,fun _ _ => Nat.le_refl _,fun _ _ _ h => h⟩

variable (w : Starts) (i : Side) (day : Nat)
def opened (xs : List AmountOnDay) :=
  xs.map (fun x => AmountOnDay.mk (w.first i x.day) x.amount)

theorem mass (xs : List AmountOnDay) :
    (opened w i xs).map AmountOnDay.amount = xs.map AmountOnDay.amount := by
  simp [opened,List.map_map,Function.comp_def]

theorem more (xs : List AmountOnDay) :
    Security.totalBy xs day ≤ Security.totalBy (opened w i xs) day := by
  unfold Security.totalBy opened
  generalize 0 = a
  suffices ∀ b, a ≤ b →
    xs.foldl (fun n (x : AmountOnDay) => if x.day ≤ day then n + x.amount else n) a ≤
    (xs.map (fun x => AmountOnDay.mk (w.first i x.day) x.amount)).foldl
      (fun n x => if x.day ≤ day then n + x.amount else n) b from this a (Nat.le_refl _)
  induction xs generalizing a with
  | nil => exact fun _ h => h
  | cons x xs ih =>
    intro b le
    simp only [List.map,List.foldl_cons]
    apply ih
    have e := w.ordered i x.day
    split <;> split <;> omega

variable (st next : State s) (terms : Terms K)
def available :=
  let a := schedule st terms i
  min (a.position day).balance
    (Security.totalBy (opened w i a.schedule) day - Security.totalBy a.payments day)

theorem due_le : dueNow st terms day i ≤ available w i day st terms := by
  have le := more w i day (schedule st terms i).schedule
  simp only [dueNow,available,Security.Installments.position,Security.Installments.positionAfterReturns,
    Nat.sub_zero]
  omega

theorem point_exact : available point i day st terms = dueNow st terms day i := by
  have eq (xs : List AmountOnDay) : opened point i xs = xs := by
    induction xs <;> simp_all [opened,point]
  simp [available,dueNow,eq,Security.Installments.position,Security.Installments.positionAfterReturns]

variable (e : Evidence)
def required :=
  if (e.policy i).permits then 0 else applied st next i - available w i day st terms

def accepts :=
  (0 < applied st next i → e.arose i ≤ day) ∧ required w i day st next terms e ≤ e.acceptedEarly i

instance : Decidable (accepts w i day st next terms e) := by unfold accepts; infer_instance

theorem difference :
    accepts w i day st next terms e ∧ ¬ supported st next terms day e i ↔
      e.arose i ≤ day ∧ (e.policy i).permits = false ∧
      dueNow st terms day i + e.acceptedEarly i < applied st next i ∧
      applied st next i ≤ available w i day st terms + e.acceptedEarly i := by
  unfold accepts required supported needsConsent
  cases (e.policy i).permits <;> simp <;> omega

theorem preserve (h : supported st next terms day e i) :
    accepts w i day st next terms e := by
  have le := due_le w i day st terms
  unfold accepts required
  unfold supported needsConsent at h
  cases p : (e.policy i).permits <;> simp [p] at * <;> omega

end Obligations.Audit.BookEarly
