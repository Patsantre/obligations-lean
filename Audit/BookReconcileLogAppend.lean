import Audit.BookReconcileLogReject
namespace Obligations.Audit.BookReconcileLog
open BookTransferLog
open BookBankGap (actual)
open BookRecoup (Credit)
open Surety (Moment)
open IndependentGuarantee.Variation (byTime)
open IndependentGuarantee.BeneficiaryLiability
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

theorem appended (todo seen out extra : List Refund) (h : collect todo seen = .ok out) :
    collect (todo ++ extra) seen = collect extra out.reverse := by
  induction todo generalizing seen with
  | nil =>
    have e : seen.reverse = out := Except.ok.inj h
    rw [←e,List.reverse_reverse,List.nil_append]
  | cons a todo ih =>
    rw [List.cons_append,step]
    rw [step] at h
    cases e : seen.lookup a.1 <;> rw [e] at h
    · exact ih _ h
    · rename_i v
      by_cases eq : v = a.2
      · subst v;simpa using ih seen (by simpa using h)
      simp [eq] at h

theorem fixed (todo seen out : List Refund) (h : collect todo seen = .ok out)
    (start : collect seen.reverse [] = .ok seen.reverse) :
    collect out [] = .ok out := by
  induction todo generalizing seen with
  | nil =>
    have e : seen.reverse = out := Except.ok.inj h
    exact e ▸ start
  | cons a todo ih =>
    rw [step] at h
    cases e : seen.lookup a.1 <;> rw [e] at h
    · apply ih (a::seen) h
      rw [List.reverse_cons,appended _ _ _ _ start,List.reverse_reverse,step,e]
      exact congrArg Except.ok (List.reverse_cons a seen)
    · rename_i v
      by_cases eq : v = a.2
      · subst v;exact ih _ (by simpa using h) start
      simp [eq] at h

theorem membership (ys out : List Refund) (t : Moment)
    (h : restorationRows ys t = .ok out) (a : Refund) :
    a ∈ out ↔ a ∈ filtered ys t := by
  rw [rows] at h
  simpa using (complete _ _ _ h (by simp [agrees])).2 a

end Obligations.Audit.BookReconcileLog
