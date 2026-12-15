import Audit.BookOrderMixedInterBalance
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I J : Type} [DecidableEq P]
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace Proceedings
open Setoff SetoffOrderAgreement

namespace Interleave
open BatchTimeline (Ledger Notices write)
open BatchPayments (Answer)
namespace TimedReplay

variable (ns : Notices P) (seen : Moment) (b : Ledger P) (xs : Queue P)

variable {a : Archive P} {rows : List (Notice String)}
variable (ds : I → Draft a rows) (policy : Policy P) (vs : I → Input P)
  (edge : I → I → Bool) (rules : J → Constraint)
local notation "F" => fits ds policy vs edge rules
local notation "K" => keyOf vs (reference ∘ vs)
local notation "T" => proposed ds policy

def examineRoute (test : Test P) := sparse (run ns seen b xs.length [] xs test)

def query (db : Journal String P) (log : List (Notice String)) (vs : I → Input P)
    (edge : I → I → Bool) (rules : J → Constraint) (ids : List I) (js : List J) (test : Test P) :=
  audit db log vs edge (plusTest rules (examineRoute ns seen b xs test)) ids (none :: js.map some)

def result (test : Test P) :=
  ∃ r, F r ∧ ∃ rows out, Route ns seen b r [] xs rows out ∧ test rows out = true

theorem small (h : filed ds policy vs) (ids : List I) (js : List J) (test : Test P) :
    query ns seen b xs a.journal rows vs edge rules ids js test = some true ↔
      ∃ r, slice ds policy vs edge rules ids js r ∧
        ∃ lines out, Route ns seen b r [] xs lines out ∧ test lines out = true := by
  rw [query,slice_exact _ _ _ _ _ h]
  apply exists_congr
  intro r
  apply and_congr_right
  intro fit
  rw [examineRoute,sparse_exact _ fit.1,run_exact _ _ _ fit.1 _ _ _ _ rfl]

theorem cases105 (h : filed ds policy vs) (ids : List I) (js : List J)
    (ci : ∀ i, i ∈ ids) (cj : ∀ j, j ∈ js) (test : Test P) :
    query ns seen b xs a.journal rows vs edge rules ids js test = some true ↔
      result ns seen b xs ds policy vs edge rules test := by
  rw [small _ _ _ _ _ _ _ _ _ h]
  constructor
  · rintro ⟨r,⟨c,ok,all,same⟩,rest⟩
    have ex : explains ds K (restrict r) := fun i => ok i (ci i)
    refine ⟨r,⟨ex,c,fun j => all j (cj j),?_⟩,rest⟩
    rw [Fixed.shared105,computed]
    intro i l e
    have m := same i (ci i) l (ci l)
    simpa [e,Fixed.pass,Fixed.agrees_exact] using m
  rintro ⟨r,m,rest⟩
  exact ⟨r,eachSlice _ _ _ _ _ m ids js,rest⟩

theorem all105 (h : filed ds policy vs) (test : Test P) :
    result ns seen b xs ds policy vs edge rules test ↔
      ∀ ids js, query ns seen b xs a.journal rows vs edge rules ids js test = some true := by
  have eq : result ns seen b xs ds policy vs edge rules test ↔
      ∃ r, F r ∧ (examineRoute ns seen b xs test).run r = true := by
    apply exists_congr
    intro r
    apply and_congr_right
    rintro ⟨_,hr,_⟩
    rw [examineRoute,sparse_exact _ hr,run_exact _ _ _ hr _ _ _ _ rfl]
  rw [eq,sliceCompact _ _ _ _ _ h]
  exact forall_congr' fun ids => forall_congr' fun js =>
    (slice_exact _ _ _ _ _ h ids js _).symm


end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
