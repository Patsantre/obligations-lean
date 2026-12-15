import Audit.BookOrderMixedStageCheck
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I J : Type} [DecidableEq P]
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace Proceedings
open Setoff SetoffOrderAgreement

variable (b : Discharge.Book String P) (ns : List (Setoff.Notice P)) (seen : Moment)

structure Certified (r : Relation) (out : Setoff.Result P) : Prop where
  dated : out.asOf = seen
  paired : out.PairedToSource b ns
  original : out.book = {b.throughDate seen with records := out.book.records}
  volume : ∀ id, SetoffPostingConsistency.volume id out.book.records =
    SetoffPostingConsistency.volume id (sourceBook b (ns.eraseDups.map (·.id))).records + 2 * out.applied id
  stages : ∃ ys, trace b ns seen r ys ∧ replay b ns seen ys = .ok out ∧
    ∀ m ∈ out.entries, authorized seen ns ys m ∧
      ∃ t, r (delivery m.declaration t,decision m.declaration m.decision m.effective) = true ∧
        ∃ n ∈ ns, n.id = m.declaration ∧ n.delivered = some t ∧ n.permitted seen = some true ∧
          m.decision = (if m.effective.before t then t else m.effective)

theorem certified (r : Relation) (out : Setoff.Result P) :
    responds b ns seen r (.ok out) ↔ Certified b ns seen r out := by
  constructor
  · rintro (⟨_,_,e⟩|⟨ys,⟨xs,h,o,p⟩,run⟩)
    · contradiction
    obtain ⟨date,pair,frame⟩ := posted b ns seen ys out run
    refine ⟨date,pair,frame,balanced b ns seen ys out run,ys,⟨xs,h,o,p⟩,run,?_⟩
    intro m hit
    have a := approval seen b ns h o out run m hit
    refine ⟨a,?_⟩
    obtain ⟨s,memb,tag,src,ok,_,_,t,del,_,eq⟩ := a
    refine ⟨t,?_,s.notice,src,tag.1.symm,del,ok,eq⟩
    have edge := List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp p).2 s memb
    rw [tag.1,tag.2.1,tag.2.2.1]
    simpa [issued,event,del] using edge
  intro h
  obtain ⟨ys,a,k,_⟩ := h.stages
  exact .inr ⟨ys,a,k⟩

variable {a : Archive P} {rows : List (Notice String)}
variable (ds : I → Draft a rows) (policy : Policy P) (vs : I → Input P)
  (edge : I → I → Bool) (rules : J → Constraint)
def includeCheck (accept : Response P → Bool) : Option J → Constraint
  | none => sparse (check b ns seen accept)
  | some j => rules j

theorem response105 (h : filed ds policy vs) (ids : List I) (js : List J)
    (ci : ∀ i, i ∈ ids) (cj : ∀ j, j ∈ js) (accept : Response P → Bool) :
    audit a.journal rows vs edge (includeCheck b ns seen rules accept) ids (none :: js.map some) = some true ↔
      ∃ r, fits ds policy vs edge rules r ∧ ∃ y, responds b ns seen r y ∧ accept y = true := by
  have full : ∀ j : Option J, j ∈ none :: js.map some := by
    rintro (_|j)
    · exact .head _
    exact .tail _ (List.mem_map_of_mem some (cj j))
  rw [finite105 _ _ _ _ _ h _ _ ci full]
  constructor
  · rintro ⟨r,ok,c,all,w⟩
    exact ⟨r,⟨ok,c,fun j => all (some j),w⟩,(check_exact ..).mp ((sparse_exact _ c).symm.trans (all none))⟩
  rintro ⟨r,⟨ok,c,all,w⟩,yes⟩
  refine ⟨r,ok,c,?_,w⟩
  rintro (_|j)
  · exact (sparse_exact _ c).trans ((check_exact ..).mpr yes)
  exact all j


def acceptResult (test : Setoff.Result P → Bool) : Response P → Bool
  | .error _ => false
  | .ok out => test out

def supportsAll (ids : List I) (js : List J) :=
  ∀ test, audit a.journal rows vs edge (includeCheck b ns seen rules test) ids
    (none :: js.map some) = some true ↔
      ∃ r, fits ds policy vs edge rules r ∧ ∃ y, responds b ns seen r y ∧ test y = true

theorem certificateSupported (ids : List I) (js : List J)
    (complete : supportsAll b ns seen ds policy vs edge rules ids js) (test : Setoff.Result P → Bool) :
    audit a.journal rows vs edge (includeCheck b ns seen rules (acceptResult test))
      ids (none :: js.map some) = some true ↔
      ∃ r, fits ds policy vs edge rules r ∧ ∃ out, Certified b ns seen r out ∧ test out = true := by
  rw [complete]
  constructor
  · rintro ⟨r,fit,(_|out),yes,k⟩
    · contradiction
    exact ⟨r,fit,out,(certified ..).mp yes,k⟩
  rintro ⟨r,fit,out,w,k⟩
  exact ⟨r,fit,.ok out,(certified ..).mpr w,k⟩

theorem certificate105 (h : filed ds policy vs) (ids : List I) (js : List J)
    (ci : ∀ i, i ∈ ids) (cj : ∀ j, j ∈ js) (test : Setoff.Result P → Bool) :
    audit a.journal rows vs edge (includeCheck b ns seen rules (acceptResult test))
      ids (none :: js.map some) = some true ↔
      ∃ r, fits ds policy vs edge rules r ∧ ∃ out, Certified b ns seen r out ∧ test out = true :=
  certificateSupported b ns seen ds policy vs edge rules ids js
    (response105 b ns seen ds policy vs edge rules h ids js ci cj) test

theorem excluded {r : Relation} {out : Setoff.Result P} (h : Certified b ns seen r out)
    (doc : String) (absent : ∀ n ∈ ns, n.id = doc → n.permitted seen ≠ some true) :
    out.applied doc = 0 := by
  obtain ⟨_,_,_,all⟩ := h.stages
  have empty : out.entries.filter (·.declaration == doc) = [] := by
    cases e : out.entries.filter (·.declaration == doc) with
    | nil => rfl
    | cons x xs =>
      have hit : x ∈ out.entries.filter (·.declaration == doc) := by rw [e]; exact .head _
      obtain ⟨mem,eq⟩ := List.mem_filter.mp hit
      obtain ⟨_,_,_,n,inList,id,_,ok,_⟩ := all x mem
      exact (absent n inList (id.trans (by simpa using eq)) ok).elim
  rw [Result.applied,empty]; rfl

theorem baseline {out : Setoff.Result P} (run : Setoff.evaluate b ns seen = .ok out)
    (r : Relation) (time : ∀ xs, noticeStages b ns seen = .ok xs → precedes r (byDecision xs) = true) :
    Certified b ns seen r out := by
  obtain ⟨xs,read,_,_,proof⟩ := evaluate_replays b ns seen out run
  exact (certified ..).mp (.inr ⟨_,⟨xs,read,original_order _,time xs read⟩,proof.read id⟩)

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
