import Audit.BookOrderMixedExtension
import Audit.BookOrderMixedJoint
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I J : Type} [DecidableEq P]
set_option maxRecDepth 8192
set_option maxHeartbeats 850000

variable {a : Archive P} {rows : List (Notice String)}
variable (ds : I → Draft a rows) (policy : Policy P) (vs : I → Input P)
  (edge : I → I → Bool) (rules : J → Constraint)
local notation "K" => keyOf vs (reference ∘ vs)

theorem forgetExtra (ok : joint105 ds policy vs edge rules) :
    complete105 ds policy vs (reference ∘ vs) edge := by
  obtain ⟨r,h,c,_,w⟩ := ok
  exact ⟨restrict r,h,suborder c,w⟩

theorem conservative105 :
    joint105 ds policy vs edge (fun e : Empty => nomatch e) ↔
      complete105 ds policy vs (reference ∘ vs) edge := by
  constructor
  · exact forgetExtra _ _ _ _ _
  rintro ⟨r,h,c,w⟩
  obtain ⟨chron,eq⟩ := extend_exact c
  have ok : explains ds K (restrict (extend r)) := by rw [eq]; exact h
  refine ⟨extend r,ok,chron,(fun e => nomatch e),?_⟩
  rw [Fixed.shared105,computed]
  rw [Fixed.shared105,computed] at w
  exact w

theorem erase105 (h : filed ds policy vs) (ids : List I) (ci : ∀ i, i ∈ ids) :
    audit a.journal rows vs edge (fun e : Empty => nomatch e) ids [] = some true ↔
      Timeline.audit a.journal rows vs edge ids = some true := by
  rw [finite105 ds policy vs edge _ h ids [] ci (fun e => nomatch e),
    conservative105,automatic105 ds policy vs edge h ids ci]

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
