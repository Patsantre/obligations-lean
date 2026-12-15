import Audit.BatchWireRegistry
import Audit.BatchMixedTests

namespace Obligations.Audit.BatchWireTests
open Consistency Composition PaymentAllocation WireConsistency BatchTimeline BatchPayments BatchWires
open BatchSettlement BatchWireAgreement BatchWireRegistry
open BatchSettlementTests (input start)
open BatchLiabilityTests (notices seen)
open BatchFieldTests (one)
open BatchTimelineTests (middle answer fresh)

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def sales : Sales String String Unit :=
  ⟨"К","Д",⟨"поставка",(),10,1,.unsecured⟩,⟨"подряд",(),10,1,.unsecured⟩,by decide⟩

def transfer (bankName : String) : Transfer String :=
  ⟨sales,⟨⟨700,1000⟩,by decide,by decide⟩,"цена","цена",
    ⟨bankName,"банк К","офис",some 4,some 4⟩,fun _ => "адрес",600,15⟩

def register (t : Transfer String) : Register String := ⟨fun _ => "операция",fun _ => t⟩
def docs := ["выписка","поручение","выписка"]
def between := transfer "банк Д"
def internal := transfer "банк К"

private def extract {α ε : Type} (x : Except ε α)
    (_h : (match x with | .ok _ => true | .error _ => false) = true) : α :=
  match x with
  | .ok a => a
  | .error _ => False.elim (by contradiction)

noncomputable def initial := extract (Setoff.evaluate start notices middle.stamp) rfl

theorem before : Setoff.evaluate start notices middle.stamp = .ok initial := rfl
theorem left : opening middle.stamp middle.stamp initial middle.payment.first = some 700 := rfl
theorem right : opening middle.stamp middle.stamp initial middle.payment.second = some 1000 := rfl

theorem duplicate :
    events .sarbash seen.day (register between) docs = [middle] ∧
    events .plenum54 seen.day (register internal) docs = [middle] := ⟨rfl,rfl⟩

theorem example_case (mode : Reading) (name : String)
    (date : legalDay (transfer name).wire mode = some (some 4)) :
    ∃ x, Witness (model fresh one seen mode (register (transfer name)) docs) input ([answer],x) ∧
      x.1.ledger.applied "А" = 300 ∧ x.1.ledger.applied "Б" = 100 ∧
      (x.1.views ()).1 = 0 ∧ (x.1.views ()).2.interest = .ok 2 ∧
      (x.1.views ()).2.damages = .ok 18 := by
  obtain ⟨x,w,result⟩ := BatchMixedTests.reconciled
  have v : visible (transfer name) mode seen.day = some 4 := (visible_iff ..).mpr ⟨date,by decide⟩
  have lines : rows mode seen.day (register (transfer name)) docs = [("операция",4)] := by
    change collect mode seen.day (register (transfer name)) ["операция"] = _
    simp [collect,register,v]
  have es : events mode seen.day (register (transfer name)) docs = [middle] := by
    rw [events,lines]
    rfl
  refine ⟨x,(BatchWireRegistry.exact ..).mpr ⟨?_,?_,?_⟩,result⟩
  · unfold base
    rw [es]
    exact w
  · intro k _
    change legalDay (transfer name).wire mode ≠ none
    rw [date]
    simp
  · intro n k day hit
    rw [lines] at hit
    cases n with
    | succ n => simp at hit
    | zero =>
      cases Option.some.inj hit
      intro l run
      have eq : l = initial := Except.ok.inj (run.symm.trans before)
      subst l
      exact ⟨left,right⟩

theorem primary :
    ∃ x, Witness (model fresh one seen .sarbash (register between) docs) input ([answer],x) ∧
      (statement between .sarbash seen.day 4).transfer.debit = 615 ∧
      (x.1.views ()).2.interest = .ok 2 ∧ (x.1.views ()).2.damages = .ok 18 := by
  obtain ⟨x,w,_,_,_,interest,damages⟩ := example_case .sarbash "банк Д" rfl
  obtain ⟨r,index,report⟩ := w.1.2.2.2 0 "операция" 4 rfl
  have same : answer = r := Option.some.inj index
  subst r
  exact ⟨x,w,report.2.2.2.2.2.1,interest,damages⟩
theorem later :
    ∃ x, Witness (model fresh one seen .plenum54 (register internal) docs) input ([answer],x) := by
  obtain ⟨x,w,_⟩ := example_case .plenum54 "банк К" rfl
  exact ⟨x,w⟩

theorem gap_kept :
    (bank (s := sales)).gap (view internal .sarbash seen.day) .date ∧
    (∀ x, ¬ Witness (model fresh one seen .sarbash (register internal) docs) input x) ∧
    legalDay internal.wire .plenum54 = some (some 4) :=
  source_gap fresh one seen (register internal) docs input "операция" (by decide) rfl

def wrong := {between with prices := ⟨⟨1000,1000⟩,by decide,by decide⟩}

theorem stale : ¬ ∃ x, Witness (model fresh one seen .sarbash (register wrong) docs) input x := by
  rintro ⟨x,w⟩
  have check := w.1.2.2.1 0 "операция" 4 rfl initial before
  have bad : (700 : Nat) = 1000 := Option.some.inj (left.symm.trans check.1)
  exact (by decide : (700 : Nat) ≠ 1000) bad

end Obligations.Audit.BatchWireTests
