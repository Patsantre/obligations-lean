import Audit.BatchCounterExample
import Audit.BatchCounterBook

namespace Obligations.Audit.BatchCounterTests
open BatchCounterExample BatchCounterSeries BatchCounterBands BatchHandoverTests
open BatchSettlementTests (input)
open BatchTimelineTests (answer fresh)
open BatchTimingTests (standard)
open BatchLiabilityTests (seen)
open BatchFieldTests (one)
open BatchAssignedTests (separate beforeCash)
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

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
noncomputable def z3 := get (assess f dir p2 250 i3) rfl
noncomputable def p3 := carry i3 z3 ++ p2

theorem separateRent : ∀ t ∈ input.history.1.duties, t.target ≠ rent.target := by
  intro t h
  change t ∈ [BatchSettlementTests.extra,BatchLiabilityTests.duty "поставка" BatchLiabilityTests.price,
    BatchLiabilityTests.duty "аванс" BatchLiabilityTests.advance] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl <;> decide

theorem clean (h : Instruction String) :
    ∀ r ∈ f.template.other.records, r.ground ≠ .setoff h.filing.id := by
  intro r mem
  change r ∈ [gap] at mem
  simp at mem
  subst r
  intro bad
  contradiction

theorem ok1 : good f dir input [] 0 i1 :=
  ⟨rfl,rfl,rfl,clean i1,⟨["банк"],rfl⟩,rfl,by decide,beforeCash,by decide,by decide,by decide,
    separate,by decide,⟨by decide,by decide,rfl,rfl,rfl⟩,⟨rfl,rfl⟩,z1,rfl⟩

theorem ok2 : good f dir input p1 100 i2 :=
  ⟨rfl,rfl,rfl,clean i2,⟨["банк"],rfl⟩,rfl,by decide,beforeCash,by decide,by decide,by decide,
    separateRent,by decide,⟨by decide,by decide,rfl,rfl,rfl⟩,⟨rfl,rfl⟩,z2,rfl⟩

theorem ok3 : good f dir input p2 250 i3 :=
  ⟨rfl,rfl,rfl,clean i3,⟨["банк"],rfl⟩,rfl,by decide,beforeCash,by decide,by decide,by decide,
    separate,by decide,⟨by decide,by decide,rfl,rfl,rfl⟩,⟨rfl,rfl⟩,z3,rfl⟩

theorem trace : follows f dir input [] 0 series rows :=
  ⟨ok1,z1,rfl,rfl,ok2,z2,rfl,rfl,ok3,z3,rfl,rfl,trivial⟩

theorem accepted : acceptable f rows := by
  refine ⟨⟨by decide,by decide,rfl,by decide,by decide,rfl,by decide,by decide,rfl,trivial⟩,?_⟩
  intro k hk
  change k ∈ [loan.target,rent.target,loan.target] at hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl|rfl|rfl <;> rfl

theorem admissible : domain f dir input series :=
  ⟨rfl,by simp [series],rows,trace,accepted⟩

theorem common : ∃ x, BatchCounterBook.result f dir input series [answer,result] x rows
    standard seen fresh one := by
  obtain ⟨x,_,w,_⟩ := combined
  exact ⟨x,BatchCounterBook.agree f dir input series _ x rows standard seen fresh one
    w admissible.2.1 trace accepted⟩

noncomputable def finalBook := {book with records := p3 ++ book.records}
theorem remaining :
    finalBook.remaining loan.target ⟨10,0⟩ ⟨10,0⟩ = .ok 250 ∧
    finalBook.remaining rent.target ⟨10,0⟩ ⟨10,0⟩ = .ok 350 ∧
    charge loan.target rows = 200 ∧ charge rent.target rows = 150 :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem ordered :
    BatchSetoffBands.packed "порядок" 0 400 500 750
      [m "порядок" 8 0 400 50,m "порядок" 8 50 450 50] = true ∧
    BatchSetoffBands.packed "порядок" 0 400 500 750
      [m "порядок" 8 50 450 50,m "порядок" 8 0 400 50] = false := ⟨rfl,rfl⟩

theorem distinct :
    CoverageMultiplicity.hits (slices loan.target rows) 0 = 1 ∧
    CoverageMultiplicity.hits (slices rent.target rows) 0 = 1 ∧
    CoverageMultiplicity.hits (slices loan.target rows) 50 = 0 := ⟨rfl,rfl,rfl⟩

theorem chronological :
    BatchSetoffDates.applied 8 (BatchCounterOrder.actual rows) = 100 ∧
    BatchSetoffDates.applied 9 (BatchCounterOrder.actual rows) = 250 ∧
    BatchSetoffDates.applied 10 (BatchCounterOrder.actual rows) = 350 := ⟨rfl,rfl,rfl⟩

noncomputable def restarted := get (assess f dir [] 250 i3) rfl
noncomputable def lost := [v1,v2,posting i3 restarted]

theorem rejected : check (nominal f loan.target) (slices loan.target lost) = false := by rfl

theorem invalid : ¬ acceptable f lost := by
  intro h
  have wrong : false = true := rejected.symm.trans (h.2 loan.target (List.Mem.head _))
  contradiction

end Obligations.Audit.BatchCounterTests
