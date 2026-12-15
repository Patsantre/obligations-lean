import Audit.BookPaymentLiability

namespace Obligations.Audit.BookPaymentLiabilityTests
open Consistency Composition BookPayments BookReadings PaymentAllocation

def c : Contract := ⟨{},⟨0,1,by decide⟩,⟨0,4,by decide⟩,.unsecured,.unsecured,
  fun _ => ⟨False,False,fun _ _ => False⟩⟩
def h : Horizon := ⟨⟨4,0⟩,⟨4,0⟩⟩
def start : Surety.Moment := ⟨0,0⟩
def b : Amounts := ⟨2100,100⟩
def first : Transfer := ⟨⟨1,0⟩,100,.atPayment .first⟩
def second : Transfer := ⟨⟨2,0⟩,1000,.atPayment .first⟩
def xs := [first,second]
def rs : List Record := (compile c h start b xs).toOption.get (by rfl)
theorem pass : compile c h start b xs = .ok rs := rfl

def key (s : Side) : Discharge.Target String String :=
  ⟨"поставка",if s = .first then "товар" else "второй","Д","К"⟩
theorem different : distinct key := ⟨by decide,rfl,rfl⟩
def file : Damages.File String String :=
  let f := CourtAwardHistory.Examples.beforeDecision.ledger.file
  {f with ref := {f.ref with occurred := ⟨2,0⟩},completeThrough := h.cut}

def d : Interest String String :=
  ⟨.first,"рубль","округ",
    ⟨0,1,"рубль",fun _ => .common,fun _ _ _ => none,fun _ => some 3650,
      fun _ _ _ => none,fun _ => none⟩,fun _ => .liable,file,⟨some 2,some 4,4,4⟩,
    ⟨20,0,0,0⟩,[],[],[]⟩

abbrev model := jointModel c h start b xs rs key "просрочка" d sarbash
abbrev atDate := assess (date h) sarbash

theorem admissible : model.admissible atDate := by
  refine ⟨rfl,⟨in_scope _ _ _ _ _ _ pass,rfl⟩,?_⟩
  change (DefaultInterestConsistency.model String String).admissible
    (assessInterest c h start b rs key "просрочка" d)
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,by decide,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem result :
    ∃ out, Witness model atDate out ∧
      baseAt c start b rs out.1.1 .first 1 = some 2000 ∧
      baseAt c start b rs out.1.1 .first 2 = some 1000 ∧
      out.2.interest = .ok 4 ∧ out.2.damages = .ok 16 := by
  obtain ⟨out,w⟩ := joint c h start b xs rs pass key "просрочка" different d sarbash atDate admissible
  have a := (w.1.2.2.1 1).1
  have z := (w.1.2.2.1 2).1
  have report := w.1.2.1.1
  exact ⟨out,w,a.symm,z.symm,by rw [report]; rfl,by rw [report]; rfl⟩

end Obligations.Audit.BookPaymentLiabilityTests
