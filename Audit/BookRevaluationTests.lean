import Audit.BookRevaluationJoint
import Audit.BookCurrencyWindowTests

namespace Obligations.Audit.BookRevaluationTests
open Consistency Composition BookRevaluation BookReadings BookWireTests BookUseTests
open BookCurrencyWindowTests BookPaymentLiabilityTests BookSanctionTests BookLossTests
open BookLossReviewTests PaymentAllocation

def fx (i : Side) : BookRevaluation.Clause :=
  match i with
  | .first => ⟨floating,id⟩
  | .second => ⟨clause i,id⟩

def g : Dossier sales Nat String :=
  ⟨w,sarbash,fx,c,h,"просрочка",{afterReview with accrual := ⟨some 2,some 4,8,8⟩},
    policy,BookLossTests.cap false false,j,losses,previous,BookUseTests.terms,row⟩

def days : Series := (calendar g).toOption.get (by rfl)

theorem read : calendar g = .ok days := rfl
example : (days 0).debts .first = ⟨30,20,2100,0⟩ ∧
    (days 1).debts .first = ⟨0,0,2000,0⟩ ∧
    (days 2).debts .first = ⟨0,0,3000,0⟩ ∧
    ((days 2).units .first).outstanding = ⟨4500,7,by decide⟩ ∧
    (days 4).surplus .first = 0 := ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem admitted : inputs g days := by
  refine ⟨read,scope,period,?_,?_,applicable false false,BookLossReviewTests.aligned,
    rfl,rfl,original⟩
  · intro i
    cases i <;> rfl
  · exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,by decide,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
      rfl,rfl,.inr ⟨16,rfl⟩,rfl,rfl,rfl,rfl,rfl⟩

theorem simultaneous : ∃ x, Witness (BookRevaluation.model g) (BookRevaluation.date g) (days,x) ∧
    x.claims.interest = .ok 8 ∧ x.sanctions.combined = some ⟨8,16,6⟩ ∧
    BookLoss.application (docket g days) g.limit x.sanctions.choice x.limit.2 =
      some (.ok ⟨8,16,6⟩) := by
  have valid := admitted.2.2.2.2.1
  obtain ⟨x,v,pick⟩ := (BookRevaluation.extend g days admitted (some 16)).mpr
    ((BookSanctions.filed _ valid (doc := doc 16) rfl rfl _).mpr rfl)
  have laws := ((BookRevaluation.witness_iff ..).mp v).2
  have interest := (laws .interest).1.1
  have combined := ((BookSanctions.witness_iff ..).mp (laws .sanction).1).2 .combined
  simp only [BookSanctions.law,pick] at combined
  have limit : x.limit.2 = fun n => min n (BookLoss.ceiling (docket g days) g.limit) :=
    (laws .limit).1.1.2.1
  refine ⟨x,v,?_,combined.1,?_⟩
  · rw [interest]; rfl
  · rw [pick,limit]; rfl

def falling : BookCurrency.Terms := {floating with evidence :=
  ⟨fun _ n => .centralBank (if n < 2 then ratio else ⟨7,12,by decide,by decide⟩),
   fun _ _ _ => .undetermined⟩}

def revisedFX (f : BookCurrency.Terms) (i : Side) : BookRevaluation.Clause :=
  match i with
  | .first => ⟨f,id⟩
  | .second => fx i

example : (snapshotAt w sarbash (revisedFX falling) 2).map
    (fun z => ((z.debts .first).principal,z.surplus .first,(z.debts .second).principal)) =
      .ok (0,500,100) := rfl
example : calendar {g with fx := revisedFX unavailable} = .error (.quote 2 .rateEvidenceMissing) := rfl
example : calendar {g with wires := internal} = .error (.gap "первый") := rfl
example : calendar {g with wires := {w with rows := [one,one]}} = .error .duplicate := rfl
example : calendar {g with wires := {w with rows := [two,one]}} =
    .error (.order "первый" 1 2) := rfl

end Obligations.Audit.BookRevaluationTests
