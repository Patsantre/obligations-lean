import Audit.BookFindingPrefix
namespace Obligations.Audit.BookFinding
open IndependentGuarantee.BeneficiaryLiability
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
open IndependentGuarantee.Variation
open IndependentGuarantee.Presentation (Filing)
variable {Key Party : Type} [DecidableEq Key] [DecidableEq Party]

variable (f : IndependentGuarantee.Variation.File Key Party) (m : Recourse Key Party)
  (d : Dossier Key Party) (asOf : Moment)

theorem evaluate_result {xs ys : List Finding} (sameResult : unchanged (actual xs asOf) (actual ys asOf))
    (g : TermsOf Key Party) (raw : Filing Key Party) (z : Award Party Key)
    (ok : evaluate f m d asOf g raw xs = .ok z) :
    evaluate f m d asOf g raw ys = .ok z := by
  unfold evaluate at *
  cases e : actual xs asOf with
  | error => rw [e] at ok;cases ok
  | ok a =>
    rw [e] at ok sameResult
    cases u : actual ys asOf with
    | error => rw [u] at sameResult;cases sameResult
    | ok b =>
      rw [u] at sameResult
      obtain ⟨tieAt,proper,setEq⟩ := sameResult
      let read := fun k => conduct f raw k a.knownAt
      change (traceOf read a.grounds >>= post f m d asOf g a.payableAnyway) = .ok z at ok
      change (traceOf (fun k => conduct f raw k b.knownAt) b.grounds >>=
        post f m d asOf g b.payableAnyway) = .ok z
      rw [←tieAt,←proper]
      cases l : traceOf read a.grounds with
      | error => rw [l] at ok; cases ok
      | ok ps =>
        rw [l] at ok
        obtain ⟨qs,r,h⟩ := transfer read setEq l
        change (traceOf read b.grounds >>= post f m d asOf g a.payableAnyway) = _
        rw [r]
        change post f m d asOf g a.payableAnyway qs = _
        rw [←post_eq f m d asOf g _ (uniqueTime read l) (uniqueTime read r) h]
        exact ok

theorem evaluate_transfer {xs ys : List Finding} (eq : equivalent xs ys)
    (g : TermsOf Key Party) (raw : Filing Key Party) (z : Award Party Key)
    (ok : evaluate f m d asOf g raw xs = .ok z) :
    evaluate f m d asOf g raw ys = .ok z :=
  evaluate_result f m d asOf (invariant eq asOf) g raw z ok

end Obligations.Audit.BookFinding
