import Audit.BookOrderMixedStageDiagnosis
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I J : Type} [DecidableEq P]
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace Proceedings
open Setoff SetoffOrderAgreement

variable {r u : Relation}

theorem simultaneous {x y : Stage P} (hr : chronological r) (hu : chronological u)
    (a : r (event y,event x) = false) (b : u (event x,event y) = false) :
    x.decision = y.decision := by
  have l : ¬ y.decision.before x.decision = true := fun h =>
    Bool.false_ne_true (a.symm.trans (hr.2 (event y,event x) h))
  have k : ¬ x.decision.before y.decision = true := fun h =>
    Bool.false_ne_true (b.symm.trans (hu.2 (event x,event y) h))
  cases hx : x.decision
  cases hy : y.decision
  simp [hx,hy,Moment.before] at l k
  congr 1 <;> omega

theorem pivot (hr : chronological r) (hu : chronological u) (xs ys : Stages P)
    (files : sameFiles xs ys) (a : aligned r xs = true) (b : aligned u ys = true) (diff : xs ≠ ys) :
    ∃ x ∈ xs, ∃ y ∈ xs, x.notice.id ≠ y.notice.id ∧ x.decision = y.decision ∧
      r (event x,event y) = true ∧ u (event y,event x) = true := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact (diff rfl).elim
    | cons y ys => cases found (xs := y :: ys) (ys := []) (fun i => (files i).symm) y (.head _)
  | cons x xs ih =>
    cases ys with
    | nil => cases found files x (.head _)
    | cons y ys =>
      simp only [aligned,Bool.and_eq_true,List.all_eq_true,Bool.not_eq_true'] at a b
      by_cases ne : x = y
      · subst y
        have tail : sameFiles xs ys := by
          intro id
          have eq := files id
          cases h : x.notice.id == id <;> simpa [List.filter,h] using eq
        obtain ⟨i,m,j,n,h⟩ := ih ys tail a.2 b.2 (fun p => diff (p ▸ rfl))
        exact ⟨i,.tail _ m,j,.tail _ n,h⟩
      have mx := (List.mem_cons.mp (found files x (.head _))).resolve_left ne
      have my := (List.mem_cons.mp (found (xs := y :: ys) (ys := x :: xs)
        (fun i => (files i).symm) y (.head _))).resolve_left (Ne.symm ne)
      have ids : x.notice.id ≠ y.notice.id := by
        intro id
        have flt := files y.notice.id
        simp [List.filter,id] at flt
        exact ne flt.1
      have e : event x ≠ event y := fun eq => ids ((decision_exact ..).mp eq).2.1
      have l := a.1 y my
      have k := b.1 x mx
      exact ⟨x,.head _,y,.tail _ my,ids,simultaneous hr hu l k,
        (hr.1.total _ _ e).resolve_right (by simp [l]),
        (hu.1.total _ _ e).resolve_left (by simp [k])⟩


variable (b : Discharge.Book String P) (ns : List (Setoff.Notice P)) (seen : Moment)

def reversedPair (f g : Relation) :=
  ∃ xs, noticeStages b ns seen = .ok xs ∧
    ∃ x ∈ byDecision xs, ∃ y ∈ byDecision xs,
      x.notice ∈ ns ∧ y.notice ∈ ns ∧ x.notice.id ≠ y.notice.id ∧ x.decision = y.decision ∧
      f (event x,event y) = true ∧ g (event y,event x) = true

theorem differentResponses (hr : chronological r) (hu : chronological u) {v w : Response P}
    (l : responds b ns seen r v) (k : responds b ns seen u w) (ne : v ≠ w) :
    reversedPair b ns seen r u := by
  rcases l with ⟨e,h,rfl⟩|⟨ys,⟨xs,h,o,a⟩,rfl⟩ <;>
    rcases k with ⟨d,t,rfl⟩|⟨zs,⟨ws,t,p,c⟩,rfl⟩ <;> rw [h] at t <;> cases t
  · exact (ne rfl).elim
  obtain ⟨x,m,y,n,key⟩ := pivot hr hu ys zs (fun i =>
    ((order_preserves_stages o).2 i).symm.trans ((order_preserves_stages p).2 i))
    (Bool.and_eq_true _ _ |>.mp a).1 (Bool.and_eq_true _ _ |>.mp c).1
    (fun eq => ne (congrArg (replay b ns seen) eq))
  have fromList := sourced b ns seen h o
  exact ⟨xs,h,x,(order_mem o x).mpr m,y,(order_mem o y).mpr n,
    (fromList x m).1,(fromList y n).1,key⟩

variable {C V E : Type} (cs : List C) (view : Setoff.Result P → C → Except E V)
variable {a : Archive P} {rows : List (Notice String)}
variable (ds : I → Draft a rows) (policy : Policy P) (vs : I → Input P)
  (edge : I → I → Bool) (rules : J → Constraint)
local notation "F" => fits ds policy vs edge rules

theorem dispute (h : conflict cs view b ns seen ds policy vs edge rules) :
    ∃ f g, F f ∧ F g ∧ reversedPair b ns seen f g ∧
      ∃ x y, Certified b ns seen f x ∧ Certified b ns seen g y ∧
      ∃ c ∈ cs, ∃ v w, view x c = .ok v ∧ view y c = .ok w ∧ v ≠ w := by
  obtain ⟨f,g,hf,hg,x,y,l,k,c,m,v,w,p,q,ne⟩ := h
  refine ⟨f,g,hf,hg,?_,x,y,l,k,c,m,v,w,p,q,ne⟩
  obtain ⟨_,hr,_⟩ := hf
  obtain ⟨_,hu,_⟩ := hg
  apply differentResponses b ns seen hr hu ((certified ..).mpr l) ((certified ..).mpr k)
  intro eq
  cases eq
  exact ne (Except.ok.inj (p.symm.trans q))

theorem fixedPriority (priority : ∀ f g, F f → F g → ¬ reversedPair b ns seen f g)
    {f : Relation} (hf : F f) {x : Setoff.Result P} (cert : Certified b ns seen f x)
    (read : ∀ c ∈ cs, ∃ v, view x c = .ok v) :
    JointlyRealizable (model cs view b ns seen ds policy vs edge rules) := by
  rw [joint_exact]
  refine ⟨f,hf,x,cert,?_⟩
  intro g hg y resp
  have eq : (.ok x : Response P) = y := by
    apply Classical.byContradiction
    intro ne
    apply priority f g hf hg
    obtain ⟨_,hr,_⟩ := hf
    obtain ⟨_,hu,_⟩ := hg
    exact differentResponses b ns seen hr hu ((certified ..).mpr cert) resp ne
  refine ⟨x,eq.symm,?_⟩
  intro c m
  obtain ⟨v,h⟩ := read c m
  exact ⟨v,h,h⟩

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
