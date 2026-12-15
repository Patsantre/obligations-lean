import Audit.BookPenaltyCutsRange
import Audit.BookCurrencyMath
namespace Obligations.Audit.BookPenaltyCuts
open Penalty BookForfeit
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
variable {K P : Type} [DecidableEq K]

structure Case (K : Type) where
  agreement : Agreement K
  event : Nat
  law : Option Statutory
  selected : Selected
  liability : Nat → Liability
  previous : List Record
  period : Period
  day : Nat
  hearing : Hearing

variable (c : Case K) (key : K)

def source := Penalty.select key .contract c.law (some (clause c.agreement key c.event))

def chosen := source c key = .ok (some c.selected) ∧
  ((clause c.agreement key c.event).instrument.recognizes key .contract = true ↔
    accepted c.agreement key c.event) ∧
  ∀ l, c.law = some l →
    some c.selected = some ⟨.statute,l.tariff⟩ ∨
    ∃ t, some c.selected = some ⟨.increasedStatute,t⟩ ∧ l.increaseAllowed = true ∧
      dominates l.tariff t ∧ ∃ x, l.tariff.scaledAt x < t.scaledAt x

def sourceOK := match source c key with
  | .ok (some s) => decide (s = c.selected)
  | _ => false

theorem sourceExact : sourceOK c key = true ↔ chosen c key := by
  have eq : sourceOK c key = true ↔ source c key = .ok (some c.selected) := by
    unfold sourceOK
    cases source c key with
    | error _ => simp
    | ok w => cases w <;> simp
  rw [eq]
  refine ⟨fun h => ⟨h,form_iff ..,fun l e => ?_⟩,And.left⟩
  unfold source at h
  rw [e] at h
  exact floor _ _ _ _ _ h

def rows := (⟨c.period,c.day,c.hearing.due * 10000⟩ : Record) :: c.previous

variable (i : Incident K P)

def history := (candidates i (rows c)).any fun ds =>
  (rows c).all fun r =>
    decide (charge i c.selected.tariff r.period r.day (fun d => decide (d ∈ ds)) = r.expected)

theorem historyExact : history c i = true ↔ ∃ m, agrees i c.selected.tariff (rows c) m := by
  rw [sufficient]
  simp [history,agrees,List.any_eq_true,List.all_eq_true]

theorem explicitAmount (k : Nat) :
    (nominal (k*10000)).quote .one .exact = .ok k := by
  rw [nominal,BookCurrency.reduce_quote]
  simp [BookCurrency.quoted,CurrencyClause.Rate.one]

theorem assessed (id : i.debtId = key) (basis : i.basis = .contract)
    (sel : chosen c key) (m : Mask) (ok : agrees i c.selected.tariff (rows c) m) :
    (resolve i m).accrued c.law (some (clause c.agreement key c.event)) c.period c.day =
      .ok (some ⟨c.selected.origin,c.hearing.due⟩) := by
  have e : charge i c.selected.tariff c.period c.day m = c.hearing.due*10000 :=
    ok _ (List.mem_cons_self _ _)
  have a : Penalty.select (resolve i m).debtId (resolve i m).basis c.law
      (some (clause c.agreement key c.event)) = .ok (some c.selected) := by
    simpa only [resolve,id,basis,source] using sel.1
  simp only [Incident.accrued,a,bind,Except.bind,pure,Except.pure,settled,e,
    Bounds.amount,explicitAmount,Except.mapError,if_true]

def exercise (m : Mask) :=
  agrees i c.selected.tariff (rows c) m ∧
  (resolve i m).accrued c.law (some (clause c.agreement key c.event)) c.period c.day =
    .ok (some ⟨c.selected.origin,c.hearing.due⟩)

end Obligations.Audit.BookPenaltyCuts
