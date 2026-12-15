import Audit.BatchCounterCreditTests

namespace Obligations.Audit.BatchCounterCreditMix
open BatchCounterCreditTests (cash credits amounts)
open BatchCounterExample (loan rent dir i1 i2)
open BatchCounterLater (vs rows)
open BatchCounterSeries BatchCounterBands BatchCounterClosed
open BatchSettlementTests (input)
open BatchAssignedTests (separate beforeCash)
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

def prior : Discharge.Record String String :=
  ⟨loan.target,"условие",⟨7,0⟩,.part ⟨100,125⟩,.decided true ⟨7,0⟩,
    .event (.contract "событие") (.decided true ⟨7,0⟩)⟩
def book := {BatchCounterExample.book with records := [cash 9 50 150,prior]}
def f := {BatchCounterExample.f with template := {BatchCounterExample.f.template with other := book}}
def final := addRows book rows

theorem replayed : replay f dir [] 0 [i1,i2] = some vs := by rfl

theorem actual : finalBook f dir [i1,i2] = some final := by
  have eq : BatchCounterArchive.collect f dir [] 0 [i1,i2] = some rows := by rfl
  rw [finalBook,eq]
  rfl

private def get {α ε : Type} (x : Except ε (Option α))
    (_h : x.toOption.join.isSome = true) : α :=
  match x with
  | .ok (some a) => a
  | .ok none => False.elim (by contradiction)
  | .error _ => False.elim (by contradiction)

noncomputable def z1 := get (assess f dir [] 0 i1) rfl
noncomputable def p1 := carry i1 z1 ++ []
noncomputable def z2 := get (assess f dir p1 100 i2) rfl
noncomputable def p2 := carry i2 z2 ++ p1
theorem clean (h : Instruction String) :
    ∀ r ∈ f.template.other.records, r.ground ≠ .setoff h.filing.id := by
  intro r mem
  change r ∈ [cash 9 50 150,prior] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl <;> intro bad <;> contradiction

theorem ok1 : good f dir input [] 0 i1 :=
  ⟨rfl,rfl,rfl,clean i1,⟨["банк"],rfl⟩,rfl,by decide,beforeCash,by decide,by decide,by decide,
    separate,by decide,⟨by decide,by decide,rfl,rfl,rfl⟩,⟨rfl,rfl⟩,z1,rfl⟩

theorem ok2 : good f dir input p1 100 i2 :=
  ⟨rfl,rfl,rfl,clean i2,⟨["банк"],rfl⟩,rfl,by decide,beforeCash,by decide,by decide,by decide,
    BatchCounterTests.separateRent,by decide,⟨by decide,by decide,rfl,rfl,rfl⟩,⟨rfl,rfl⟩,z2,rfl⟩

theorem trace : follows f dir input [] 0 [i1,i2] vs :=
  ⟨ok1,z1,rfl,rfl,ok2,z2,rfl,rfl,trivial⟩

theorem connected : BatchCounterCreditJoint.allCredits f dir [i1,i2] vs final :=
  BatchCounterCreditJoint.both f dir input _ _ _ trace BatchCounterLater.accepted actual

theorem distribution :
    amounts final = .ok (100,50,25) ∧
    credits final = .ok [⟨⟨9,0⟩,25⟩] ∧
    final.remaining loan.target ⟨9,0⟩ ⟨9,0⟩ = .ok 350 :=
  ⟨rfl,rfl,rfl⟩

end Obligations.Audit.BatchCounterCreditMix
