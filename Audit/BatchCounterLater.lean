import Audit.BatchCounterClosed
import Audit.BatchCounterTests

namespace Obligations.Audit.BatchCounterLater
open BatchCounterExample (loan rent dir i1 i2 m gap)
open BatchCounterSeries BatchCounterBands BatchCounterClosed
open BatchSettlementTests (input)
open BatchAssignedTests (separate beforeCash)
set_option maxHeartbeats 450000
set_option maxRecDepth 8192

def later : Discharge.Record String String :=
  ⟨loan.target,"оплата",⟨9,0⟩,.part ⟨0,50⟩,.decided true ⟨9,0⟩,
    .performance (.decided true ⟨9,0⟩) (.decided true ⟨9,0⟩)⟩
def book := {BatchCounterExample.book with records := [later]}
def f := {BatchCounterExample.f with template := {BatchCounterExample.f.template with other := book}}
def v : Posting String := ⟨loan.target,⟨"1з",8,[m "1з" 8 0 400 100]⟩⟩
def vs := [v,BatchCounterExample.v2]

theorem replayed : replay f dir [] 0 [i1,i2] = some vs := by rfl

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
def written (k : BatchPayments.Debt String) (id : String) (day amount : Nat) :
    Discharge.Record String String :=
  ⟨k,"зачёт/2/" ++ id ++ "/0",⟨7,0⟩,.part ⟨0,amount⟩,.decided true ⟨day,0⟩,.setoff id⟩

def rows := [written rent.target "2з" 9 150,written loan.target "1з" 8 100]
theorem collected : BatchCounterArchive.collect f dir [] 0 [i1,i2] = some rows := by rfl

theorem balances :
    book.remaining loan.target ⟨10,0⟩ ⟨10,0⟩ = .ok 450 ∧
    ((finalBook f dir [i1,i2]).map (fun b => b.remaining loan.target ⟨10,0⟩ ⟨10,0⟩)) =
      some (.ok 400) ∧ charge loan.target vs = 100 := by
  rw [finalBook,collected]
  exact ⟨rfl,rfl,rfl⟩

theorem clean (h : Instruction String) :
    ∀ r ∈ f.template.other.records, r.ground ≠ .setoff h.filing.id := by
  intro r mem
  change r ∈ [later] at mem
  simp at mem
  subst r
  intro bad
  contradiction

theorem ok1 : good f dir input [] 0 i1 :=
  ⟨rfl,rfl,rfl,clean i1,⟨["банк"],rfl⟩,rfl,by decide,beforeCash,by decide,by decide,by decide,
    separate,by decide,⟨by decide,by decide,rfl,rfl,rfl⟩,⟨rfl,rfl⟩,z1,rfl⟩

theorem ok2 : good f dir input p1 100 i2 :=
  ⟨rfl,rfl,rfl,clean i2,⟨["банк"],rfl⟩,rfl,by decide,beforeCash,by decide,by decide,by decide,
    BatchCounterTests.separateRent,by decide,⟨by decide,by decide,rfl,rfl,rfl⟩,⟨rfl,rfl⟩,z2,rfl⟩

theorem trace : follows f dir input [] 0 [i1,i2] vs :=
  ⟨ok1,z1,rfl,rfl,ok2,z2,rfl,rfl,trivial⟩

theorem accepted : acceptable f vs := by
  refine ⟨⟨by decide,by decide,rfl,by decide,by decide,rfl,trivial⟩,?_⟩
  intro k hk
  change k ∈ [loan.target,rent.target] at hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl|rfl <;> rfl

theorem admissible : domain f dir input [i1,i2] :=
  ⟨rfl,by simp,vs,trace,accepted⟩

theorem counterexample :
    ¬ ∀ n m, book.remaining loan.target ⟨10,0⟩ ⟨10,0⟩ = .ok n →
      ((finalBook f dir [i1,i2]).map (fun b => b.remaining loan.target ⟨10,0⟩ ⟨10,0⟩)) =
        some (.ok m) → m + BatchCounterBands.charge loan.target vs = n := by
  intro universal
  have wrong := universal 450 400 balances.1 balances.2.1
  rw [balances.2.2] at wrong
  contradiction

end Obligations.Audit.BatchCounterLater
