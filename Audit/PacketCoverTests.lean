import Audit.PacketCover

namespace Obligations.Audit.PacketCoverTests
open Consistency Composition IndependentGuarantee Variation GuaranteePresentationExamples
open PacketCover

def sent : Moment := ⟨20,17⟩
def received : Moment := ⟨23,10⟩
def paid : Moment := ⟨24,6⟩
def seen : Moment := ⟨26,0⟩
def raw := {claim with requested := 140000}
def receipt : Receipt String String := ⟨"Г","Т","банк","покупатель",.money "RUB",24,140000⟩

def increase : Delivered String String :=
  ⟨⟨6,1⟩,.notice ⟨"А",.amount (.fixed 150000),
    ⟨"Г","банк","покупатель",⟨5,0⟩,.paper,none,true,true⟩,.reserved,.laterDemands⟩⟩

def approval (principal : Bool) : Delivered String String :=
  let who := if principal then "поставщик" else "покупатель"
  let d := if principal then 10 else 8
  ⟨⟨d,4⟩,.assent ⟨"А",if principal then .principal else .beneficiary,
    ⟨"Г",who,"банк",⟨d-1,2⟩,.paper,none,true,true⟩,true,false⟩⟩

def source (consent : Bool) (p := policy) :=
  let f := file p raw
  {f with
    original := {f.original with reservedPowers := [{scope := .changeAmount,withAssent := true}]},
    givenToPrincipal := some ⟨2,0⟩, withinDay := fun _ => some 6,
    caseData := {f.caseData with receipts := [receipt]},
    events := [increase,approval false] ++ if consent then [approval true] else []}

def mandate : Recourse String String := {demands := [⟨raw.demandAt sent,sent.withinDay⟩]}

def run (consent : Bool) := (source consent).recoveryTrace mandate seen false
def amounts (consent : Bool) := (run consent).map fun tr =>
  tr.payments.map fun b => (b.limits,b.conforming,b.line.reimbursable)

theorem approved :
    amounts false = .ok [(some (140000,100000),100000,100000)] ∧
    amounts true = .ok [(some (140000,140000),140000,140000)] := ⟨rfl,rfl⟩

def book (b : Bool) := (run b).toOption.get (by cases b <;> rfl)
def first (b : Bool) := (book b).payments.head? |>.get (by cases b <;> rfl)
def termsAt (b : Bool) := (source b).originalTerms.toOption.get (by cases b <;> rfl)

def request (b : Bool) : GuaranteePacketConsistency.PacketCase String String :=
  ⟨source b,"Т",raw,termsAt b,⟨sent,.atTime received⟩,sent,received,⟨2,20,by decide⟩⟩

def assessment (b : Bool) : Assessment (Dossier String String) Unit :=
  ⟨⟨request b,mandate,book b,first b⟩,paid,seen,()⟩

set_option maxHeartbeats 1500000 in
theorem valid (b : Bool) : model.admissible (assessment b) := by
  refine ⟨⟨⟨?_,rfl⟩,trivial⟩,?_,?_,?_,?_,?_,?_⟩
  · cases b <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · cases b <;> rfl
  · cases b <;> exact .head _
  · cases b <;> rfl
  · cases b <;> rfl
  · cases b <;> rfl
  · cases b <;> rfl

theorem actual (b : Bool) :
    ∃ o, Witness model (assessment b) o ∧
      o.1.1.1 = .ok (.complete sent received) ∧
      o.1.1.2 = .ok (.running received ⟨24,28,by decide⟩) ∧
      o.2.1.proper = (if b then 140000 else 100000) ∧
      o.2.2 = (if b then 0 else 40000) := by
  obtain ⟨o,w⟩ := joint (assessment b) (valid b)
  have out := (attached _ o w).1
  have status := w.1.1.2.2.1
  have period := w.1.1.2.2.2.1
  refine ⟨o,w,?_,?_,?_,?_⟩
  · exact status
  · rw [period]; cases b <;> rfl
  · rw [out]; cases b <;> rfl
  · rw [out]; cases b <;> rfl

def lateDemand : Recourse String String := {demands := [⟨raw.demandAt received,received.withinDay⟩]}
def late := source false {policy with deadline := .receipt}
def missing :=
  let f := source false
  let incomplete := {raw with main := {raw.main with annexes := []}}
  {f with caseData := {f.caseData with filings := some [incomplete]}}
def recompute (f : File String String) (m : Recourse String String) :=
  (f.performanceRecovery m seen).map (fun r => r.regular)
theorem documents :
    recompute late lateDemand = .ok 0 ∧ recompute missing mandate = .ok 0 ∧
    recompute (source false) lateDemand = .error (.source (.presentation .recordMismatch)) :=
  ⟨rfl,rfl,rfl⟩

end Obligations.Audit.PacketCoverTests
