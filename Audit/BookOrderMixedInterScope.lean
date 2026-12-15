import Audit.BookOrderMixedInterTransfer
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

local notation "R" => Route ns seen b
local notation "A" => admitted ns seen b xs

local notation "S" => slice ds policy vs edge rules
local notation "D" => points ns seen b xs

def represents (ids : List I) (js : List J) :=
  ∀ r, S ids js r → A r →
    ∃ u, F u ∧ A u ∧ ∀ lines out, R r [] xs lines out ↔ R u [] xs lines out

theorem finiteScope (h : filed ds policy vs) :
    ∃ (ids : List I) (js : List J), ∀ (is' : List I) (js' : List J),
      (∀ i ∈ ids, i ∈ is') → (∀ j ∈ js, j ∈ js') →
      represents ns seen b xs ds policy vs edge rules is' js' := by
  let c := everyTime ns seen b xs
  obtain ⟨ids,js,ok⟩ := finiteBasis ds policy vs edge rules h (c.reads ++ pairs D)
  refine ⟨ids,js,?_⟩
  intro is' js' hi hj r m allowedR
  obtain ⟨u,n,same⟩ := ok r (shrink _ _ _ _ _ hi hj m)
  have hr := m.1
  have hu := (eachSlice _ _ _ _ _ n [] []).1
  have allowedU : A u := (every_exact ..).mp
    ((c.stable _ _ (fun e k => same e (List.mem_append_of_mem_left _ k))).trans
      ((every_exact ..).mpr allowedR))
  have agree : preserves D u r := by
    intro x a y k
    exact same _ (List.mem_append_of_mem_right _
      ((Composition.member_bind ..).mpr ⟨x,a,List.mem_map_of_mem (fun v => (x,v)) k⟩))
  exact ⟨u,n,allowedU,fun _ _ => ⟨transportAll ns seen b xs hu allowedU
    (fun x a y k => (agree x a y k).symm),transportAll ns seen b xs hr allowedR agree⟩⟩

variable (ids : List I) (js : List J)
local notation "Rep" => represents ns seen b xs ds policy vs edge rules ids js

theorem supportedQuery (h : filed ds policy vs) (support : Rep) (test : Test P) :
    query ns seen b xs a.journal rows vs edge rules ids js test = some true ↔
      result ns seen b xs ds policy vs edge rules test := by
  rw [small _ _ _ _ _ _ _ _ _ h]
  constructor
  · rintro ⟨r,m,lines,out,route,pass⟩
    obtain ⟨u,n,_,same⟩ := support r m (allowed ns seen b xs route)
    exact ⟨u,n,lines,out,(same lines out).mp route,pass⟩
  rintro ⟨r,m,rest⟩
  exact ⟨r,eachSlice _ _ _ _ _ m ids js,rest⟩

theorem supportedUniversal (h : filed ds policy vs) (support : Rep) (test : Test P) :
    universal ns seen b xs a.journal rows vs edge rules ids js test = true ↔
      everywhere ns seen b xs ds policy vs edge rules test := by
  let c := plusTest rules (violation ns seen b xs test)
  have ok : ready a.journal rows vs ids = true := by simp [ready,read_filed ds policy vs h]
  have no : universal ns seen b xs a.journal rows vs edge rules ids js test = true ↔
      ¬ audit a.journal rows vs edge c ids (none :: js.map some) = some true := by
    simp [universal,c,audit,ok]
  rw [no,slice_exact _ _ _ _ _ h]
  constructor
  · intro absent r fit clock
    apply Classical.byContradiction
    intro bad
    have m := eachSlice _ _ _ _ _ fit ids js
    exact absent ⟨r,m,(violation_exact _ _ _ _ m.1 test).mpr ⟨clock,bad⟩⟩
  rintro all ⟨r,m,yes⟩
  obtain ⟨clock,bad⟩ := (violation_exact _ _ _ _ m.1 test).mp yes
  obtain ⟨u,n,a,same⟩ := support r m clock
  obtain ⟨ls,z,route,pass⟩ := all u n a
  exact bad ⟨ls,z,(same ls z).mpr route,pass⟩


variable {C V E : Type} [DecidableEq V] (cs : List C) (view : Lines P → Setoff.Result P → C → Except E V)

theorem supportedJoint (h : filed ds policy vs) (support : Rep) :
    robust ns seen b xs cs view a.journal rows vs edge rules ids js = some true ↔
      JointlyRealizable (model ns seen b xs ds policy vs edge rules cs view) := by
  simp only [robust,supportedQuery _ _ _ _ _ _ _ _ _ ids js h support,result,
    supportedUniversal _ _ _ _ _ _ _ _ _ ids js h support,everywhere]
  constructor
  · rintro ⟨r,fit,ls,out,run,ok⟩ _ _
    refine ⟨(ls,out),⟨r,fit,run⟩,?_⟩
    rintro u _ v ⟨f,clock,eq⟩
    subst v
    obtain ⟨ys,z,m,same⟩ := ok u f clock
    exact ⟨(ys,z),m,(same_exact cs view (ls,out) (ys,z)).mp same⟩
  intro joint
  obtain ⟨⟨ls,out⟩,⟨r,fit,run⟩,sat⟩ := joint ⟨(),⟨0,0⟩,⟨0,0⟩,()⟩ trivial
  refine ⟨r,fit,ls,out,run,?_⟩
  intro u f clock
  obtain ⟨y,m,same⟩ := sat u () u ⟨f,clock,rfl⟩
  exact ⟨y.1,y.2,m,(same_exact cs view (ls,out) y).mpr same⟩


theorem fixedSample105 (h : filed ds policy vs) :
    ∃ (is₀ : List I) (js₀ : List J), ∀ (is' : List I) (js' : List J),
      (∀ i ∈ is₀, i ∈ is') → (∀ j ∈ js₀, j ∈ js') →
      ∀ {Q W Err : Type} [DecidableEq W] (qs : List Q)
        (read : Lines P → Setoff.Result P → Q → Except Err W),
      robust ns seen b xs qs read a.journal rows vs edge rules is' js' = some true ↔
        JointlyRealizable (model ns seen b xs ds policy vs edge rules qs read) := by
  obtain ⟨is₀,js₀,all⟩ := finiteScope ns seen b xs ds policy vs edge rules h
  refine ⟨is₀,js₀,?_⟩
  intro is' js' hi hj Q W Err inst qs read
  exact supportedJoint ns seen b xs ds policy vs edge rules is' js' qs read h (all is' js' hi hj)

end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
