import Audit.BookBeneficiarySolution
namespace Obligations.Audit.BookPause
open IndependentGuarantee IndependentGuarantee.GuaranteeResponse
open Surety (Moment)
variable {K P : Type}

def gate (s : Suspension K) (t : Moment) := s.inForce t && t.before s.act.cap

def basis (s : Suspension K) :=
  if s.grounds = .unjustified then Verdict.unjustified
  else if !s.withinReview || s.act.cap.before s.statedEnd then
    match s.act.disputedEffect with
    | some false => .unjustified
    | some true => s.grounds
    | none => .undetermined
  else s.grounds

theorem authority (s : Suspension K) (t : Moment) :
    s.authority t = if gate s t then basis s else .unjustified := by
  cases h : s.inForce t <;> cases b : t.before s.act.cap <;>
    simp [Suspension.authority,gate,basis,h,b]
  rfl

theorem justified (s : Suspension K) (t : Moment) :
    s.authority t = .justified ↔
      Variation.byTime s.act.start t = true ∧ t.before s.actualEnd = true ∧
        t.before s.act.cap = true ∧ s.grounds = .justified ∧
          ((s.withinReview = true ∧ s.act.cap.before s.statedEnd = false) ∨
            s.act.disputedEffect = some true) := by
  rw [authority]
  have hs : basis s = .justified ↔ s.grounds = .justified ∧
          ((s.withinReview = true ∧ s.act.cap.before s.statedEnd = false) ∨
            s.act.disputedEffect = some true) := by
    cases e : s.act.disputedEffect with
    | none => cases a : s.grounds <;> simp [basis,a,e]
    | some v => cases v <;> cases a : s.grounds <;> simp [basis,a,e] <;> split <;> simp_all
  have inside : (if gate s t then basis s else .unjustified) = .justified ↔ gate s t = true ∧ basis s = .justified := by cases gate s t <;> simp
  rw [inside,hs]
  simp [gate,Suspension.inForce,and_assoc]

theorem interval (s : Suspension K) (a b t : Moment)
    (start : s.authority a = .justified) (stop : s.authority b = .justified)
    (l : BookDispatch.le a t) (u : BookDispatch.le t b) : s.authority t = .justified := by
  rw [justified] at *
  have lo := start.1
  have hi := stop.2.1
  have cap := stop.2.2.1
  have rest := start.2.2.2
  clear start stop
  refine ⟨?_,?_,?_,rest⟩ <;> clear rest <;>
    simp [Variation.byTime,BookDispatch.le,Surety.Moment.before] at * <;> omega

end Obligations.Audit.BookPause
