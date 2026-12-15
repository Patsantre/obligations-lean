import Audit.BookOrderMixedStageBasis
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I J : Type} [DecidableEq P]
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace Proceedings
open Setoff SetoffOrderAgreement

variable {a : Archive P} {rows : List (Notice String)}
variable (ds : I → Draft a rows) (policy : Policy P) (vs : I → Input P)
  (edge : I → I → Bool) (rules : J → Constraint)
local notation "F" => fits ds policy vs edge rules
local notation "K" => keyOf vs (reference ∘ vs)
local notation "T" => proposed ds policy
local notation "S" => slice ds policy vs edge rules

variable (b : Discharge.Book String P) (ns : List (Setoff.Notice P)) (seen : Moment)

theorem sliceResponse (h : filed ds policy vs) (ids : List I) (js : List J)
    (test : Response P → Bool) :
    audit a.journal rows vs edge (includeCheck b ns seen rules test) ids
      (none :: js.map some) = some true ↔ ∃ r, S ids js r ∧ (check b ns seen test).run r = true := by
  change audit _ _ _ _ (plusTest rules (sparse (check b ns seen test))) _ _ = _ ↔ _
  rw [slice_exact _ _ _ _ _ h]
  apply exists_congr
  intro r
  exact and_congr_right (fun fit => by rw [sparse_exact _ fit.1])

local notation "A" => supportsAll b ns seen ds policy vs edge rules

theorem finiteResponses (h : filed ds policy vs) :
    ∃ (ids : List I) (js : List J), ∀ is' js', (∀ i ∈ ids, i ∈ is') → (∀ j ∈ js, j ∈ js') → A is' js' := by
  let ks := (check b ns seen (fun _ => true)).reads
  have fixed (test) : (check b ns seen test).reads = ks := by
    cases e : noticeStages b ns seen <;> simp [ks,check,e,examine]
  obtain ⟨ids,js,ok⟩ := finiteBasis ds policy vs edge rules h ks
  refine ⟨ids,js,?_⟩
  intro is' js' hi hj test
  rw [sliceResponse _ _ _ _ _ _ _ _ h]
  constructor
  · rintro ⟨r,m,pass⟩
    obtain ⟨u,n,eq⟩ := ok r (shrink _ _ _ _ _ hi hj m)
    rw [← fixed test] at eq
    exact ⟨u,n,(check_exact ..).mp (((check b ns seen test).stable u r eq).trans pass)⟩
  rintro ⟨r,m,pass⟩
  exact ⟨r,eachSlice _ _ _ _ _ m _ _,(check_exact ..).mpr pass⟩

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
