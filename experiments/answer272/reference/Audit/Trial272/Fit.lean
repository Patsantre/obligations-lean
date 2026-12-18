import Audit.Trial272.Persons
import Audit.Trial272.Terms
import Audit.Trial272.Machine
import Audit.Trial272.Veto

/-!
Связи с исходными утверждениями на тех же фактах. В этих делах в типе
исходной теоремы и в вычисляющей программе нет общего определения
проверяемого признака. В примерах с несколькими ответами проверены все строки.
-/
namespace Obligations.Audit.Trial272.Fit
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

def value (ev : Input) (i : Nat) := ev.history.2.getD i 0

namespace Address
open BookParties Persons.P007
def names (ev : Input) (c : Nat) := c = 20 ∨ c = value ev 0
def unclear (ev : Input) := ¬ ∃ p, certain 10 (.perform (60 : Nat)) (names ev) p

theorem ambiguityOfBill (ev : Input) (h : ev ∈ inputs) :
    unclear ev ↔ value ev 0 ≠ 20 := by
  have ne : value ev 0 ≠ 10 := by
    simp only [inputs,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl <;> decide
  unfold unclear names
  rw [← ambiguity _ ne]
  constructor
  · rintro ⟨x,y,hx,hy,diff⟩ eq
    rw [eq] at hx hy
    exact diff ((hx.elim id id).trans (hy.elim id id).symm)
  exact fun u => ⟨value ev 0,20,Or.inr rfl,Or.inl rfl,u⟩

theorem notary (ev : Input) (h : ev ∈ inputs) (creditor known allowed amount : Nat)
    (hz : [creditor,known,allowed,amount] ∈ actual ev) :
    (known = 0 ↔ unclear ev) ∧
    (allowed = 1 ↔ value ev 1 = 1 ∧ unclear ev) ∧
    (amount = 60 ↔ value ev 1 = 1 ∧ unclear ev) := by
  rw [ambiguityOfBill ev h]
  have eq : actual ev = separate ev := (trial.results checked ev h).2.2.1
  rw [eq] at hz
  simp only [inputs,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl <;>
    simp [separate,value,hearing,one] at hz
  all_goals first
    | (rcases hz with ⟨_,rfl,rfl,rfl⟩ <;> decide)
    | (rcases hz with ⟨_,rfl,rfl,rfl⟩|⟨_,rfl,rfl,rfl⟩ <;> decide)
end Address

namespace Part
open Consistency Composition BookTerms PartialPerformanceConsistency Terms.P023

def which (ev : Input) := division (on (value ev 0)) (on (value ev 1))

def facts (ev : Input) : Assessment History Unit :=
  ⟨⟨⟨False,False,fun s _ => s = .custom ∧ on (value ev 3) = true⟩,⟨100,value ev 2⟩⟩,
    ev.cut,ev.knownThrough,()⟩

/-- Тот же предмет, объём, источник допуска, момент и срез. -/
theorem shared (ev : Input) (h : ev ∈ inputs) :
    ((actual ev).getD 0 []).getD 2 0 = 1 ↔
    ∃ o, Witness partialOffer (facts ev) o ∧ Witness partialOffer (restricted (which ev) (facts ev)) o := by
  have valid : partialOffer.admissible (facts ev) := by
    simp only [inputs,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  rw [joint_part _ _ valid]
  simp only [PartialPerformance.EnrichmentCase.Applies311,PartialPerformance.Offer.IsPart,facts]
  simp only [inputs,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
end Part

namespace Delivery
open Damages Damages.PerformanceAfterLiability Machine Machine.P223

def file (ev : Input) : Matter String String (SaleAct String) :=
  let r : Refusal String String := ⟨target,if on (value ev 0) then sale.buyer else sale.seller,
    sale.seller,d 17,yes 17,.decided (on (value ev 1)) (d 16)⟩
  let h := if on (value ev 2) then PerformanceHistory.fulfilled ⟨14,true⟩ else .pending
  let c := sale.deliveryCase 10 ev.cut.day h ⟨True,False,False⟩ (fun _ => False) False
  {saleCase .improper delivery with performance := c,refusal := some r}

def right (ev : Input) := (file ev).MayDemand (d ev.cut.day) (d ev.knownThrough.day)
    sale.buyer sale.seller (.perform (.transferOwnership sale.item))

theorem demand (ev : Input) (h : ev ∈ inputs) :
    ((actual ev).getD 0 []).getD 2 0 = 1 ↔ right ev := by
  have same : actual ev = separate ev := (trial.results checked ev h).2.2.1
  rw [same]
  have step : (file ev).status (d ev.cut.day) (d ev.knownThrough.day) =
      .ok (if ((separate ev).getD 0 []).getD 1 0 = 1 then .released .refusal else .retained) := by
    simp only [inputs,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  unfold right Matter.MayDemand
  rw [step]
  simp only [Except.ok.injEq,exists_eq_left']
  split
  · rename_i released
    rw [iff_false_intro (barred .refusal (file ev).performance)]
    simp only [inputs,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [separate,one,hearing,bit] at released ⊢
  have fixed : (file ev).performance.obligation.duty.MatchesClaim sale.buyer sale.seller
      (.perform (.transferOwnership sale.item)) := ⟨rfl,rfl,rfl⟩
  have noExc : ¬ ∃ e, (file ev).performance.excludesCoercion e := by rintro ⟨_,h'⟩; exact h'
  simp only [Status.MayDemand,PerformanceInKind.Case.MayDemandInKind,
    PerformanceInKind.Case.BasisForCoercion,fixed,noExc,and_true,true_and]
  simp only [inputs,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [separate,file,hearing,value,one,bit,on,Sale.deliveryCase,DatedDuty.DueAndOutstanding] at *
end Delivery

namespace Merger
open Veto.P260

def parties (d : Reorganization) := unionAt d.byJoining d.included d.reg

def joined (v : Confusion.Union String) (who : String) :=
  BookUnion.after v debtor = BookUnion.after v who

instance (v : Confusion.Union String) (who : String) : Decidable (joined v who) :=
  inferInstanceAs (Decidable (BookUnion.after v debtor = BookUnion.after v who))

/-- Каждую долю проверяем по критерию совпадения должника и её держателя.
Бит включения фонда должен пережить перевод в списки лиц. -/
theorem compositionExact (a f : Bool) (reg : Nat) :
    joined (unionAt a f reg) old ∧
    (joined (unionAt a f reg) fund ↔ f = true) := by
  have x := unionCriterion (unionAt a f reg) debtor old (by decide)
  have y := unionCriterion (unionAt a f reg) debtor fund (by decide)
  unfold joined
  rw [x,y]
  cases a <;> cases f <;> exact of_decide_eq_true rfl

def merged (ev : Input) : Option Nat := do
  let d ← eventData ev
  if d.cut.day < 12 then return 0
  if d.reg == 2 || d.seen.day < 15 then none
  if d.reg == 0 then return 0
  return (if joined (parties d) old then 25000 else 0) +
         (if joined (parties d) fund then 75000 else 0)

theorem posting (ev : Input) (h : ev ∈ inputs) :
    (if ev.knownThrough.day < 15 then actual ev = one [1,0,0,0] ∧ merged ev = none else
      (actual ev).map (fun row => row.get? 1) = [merged ev] ∧
      ((actual ev).getD 0 []).getD 2 0 + ((actual ev).getD 0 []).getD 1 0 = 100000) := by
  have eq : actual ev = separate ev := (trial.results checked ev h).2.2.1
  rw [eq]
  simp only [inputs,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
end Merger

end Obligations.Audit.Trial272.Fit
