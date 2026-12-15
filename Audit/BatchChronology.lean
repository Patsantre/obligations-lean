import Audit.BatchTimeline

namespace Obligations.Audit.BatchChronology
open Consistency Composition Discharge BatchPayments BatchSettlement BatchTimeline BatchIdentityFields
open BatchParagraphs (Input)
open Surety (Moment)
variable {I P : Type} [DecidableEq P]
variable (s : Archive P) (req : I → Request P) (cut : Moment) (es : List (Event P))
  (a : Assessment (Input P) Unit) (rs : List Answer)

def finalCase : Assessment (Input P) Unit :=
  {a with history := (updateBook a.history.1 es rs,a.history.2)}

def model :=
  let m := BatchFields.model (queries s req) cut
  {m with
    admissible := fun (b : Assessment (Input P) Unit) => ordered b.knownThrough es ∧ ∃ xs,
      replay b.history.2 b.history.1 es = some xs ∧ m.admissible (finalCase es b xs)
    possible := fun (b : Assessment (Input P) Unit) (x : List Answer × Base I P) =>
      ordered b.knownThrough es ∧ path b.history.2 b.history.1 es x.1 ∧
        m.possible (finalCase es b x.1) x.2
    derives := fun (b : Assessment (Input P) Unit) n c f => ∃ xs, replay b.history.2 b.history.1 es = some xs ∧
      m.derives (finalCase es b xs) n c f
    gap := fun (b : Assessment (Input P) Unit) c => ∃ xs, replay b.history.2 b.history.1 es = some xs ∧
      m.gap (finalCase es b xs) c
    satisfies := fun (x : List Answer × Base I P) => m.satisfies x.2}

variable (x : Base I P)

theorem exact : Witness (model s req cut es) a (rs,x) ↔
    ordered a.knownThrough es ∧ replay a.history.2 a.history.1 es = some rs ∧
    Witness (BatchFields.model (queries s req) cut) (finalCase es a rs) x := by
  constructor
  · rintro ⟨⟨time,ok,base⟩,all⟩
    have result := (replay_iff ..).mpr ok
    exact ⟨time,result,base,fun n c f law => all n c f ⟨rs,result,law⟩⟩
  · rintro ⟨time,result,base,all⟩
    refine ⟨⟨time,(replay_iff ..).mp result,base⟩,?_⟩
    rintro n c f ⟨xs,run,law⟩
    cases Option.some.inj (result.symm.trans run)
    exact all n c f law

theorem realizable : JointlyRealizable (model s req cut es) := by
  rintro b ⟨time,xs,run,valid⟩
  obtain ⟨y,w⟩ := BatchIdentityFields.realizable s req cut _ valid
  exact ⟨(xs,y),(exact s req cut es b xs y).mpr ⟨time,run,w⟩⟩

theorem determined (y z : List Answer × Base I P) (h : Witness (model s req cut es) a y)
    (g : Witness (model s req cut es) a z) : y = z := by
  rcases y with ⟨xs,u⟩
  rcases z with ⟨ys,v⟩
  obtain ⟨_,r,w⟩ := (exact ..).mp h
  obtain ⟨_,t,k⟩ := (exact ..).mp g
  cases Option.some.inj (r.symm.trans t)
  exact Prod.ext rfl (BatchFields.determined _ _ _ _ _ w k)

theorem gap (run : replay a.history.2 a.history.1 es = some rs) (c) :
    (model s req cut es).gap a c ↔
    (BatchFields.model (queries s req) cut).gap (finalCase es a rs) c := by
  constructor
  · rintro ⟨xs,h,g⟩
    cases Option.some.inj (run.symm.trans h)
    exact g
  · exact fun g => ⟨rs,run,g⟩

private theorem member (b : Ledger P) (k : Debt P) (d : Duty String P)
    (read : b.findDuty k = .ok d) : d ∈ b.duties ∧ d.target = k := by
  cases h : b.duties.filter (·.target == k) with
  | nil => simp [Book.findDuty,h] at read
  | cons y ys =>
    cases ys with
    | cons => simp [Book.findDuty,h] at read
    | nil =>
      simp [Book.findDuty,h,pure,Except.pure] at read
      subst y
      have m : d ∈ b.duties.filter (·.target == k) := by rw [h]; exact .head _
      simpa using List.mem_filter.mp m

theorem history (w : Witness (model s req cut es) a (rs,x)) (i : I) :
    let q := queries s req i
    ∃ d ∈ a.history.1.duties, d.target = q.key ∧ ∃ c account,
      x.1.ledger.book.history q.key q.cut a.knownThrough = .ok c ∧
      c.schedule.paid = d.case.schedule.paid ++ additions q.key es rs ∧
      c.bindAccount q.terms q.order = .ok account ∧
      account.claims q.file q.cut a.knownThrough = .ok (x.1.views i).2 := by
  have base := ((exact ..).mp w).2.2
  have paragraph := ((BatchFields.exact ..).mp base).1
  have ok := ((BatchParagraphs.exact ..).mp paragraph).1
  have ans := ok.2.2 i
  obtain ⟨c,account,read,bound,report,_⟩ := BatchLiability.read _ _ _ _ ans
  obtain ⟨d,found,_⟩ := reference _ _ _ _ ans
  have shape := (Book.history_preserves_facts _ _ _ _ _ _ found read).2
  obtain ⟨mem,target⟩ := member _ _ _ found
  have book := Setoff.evaluate_preserves_book _ _ _ _ ok.1
  rw [book] at mem
  obtain ⟨prior,item,rfl⟩ := List.mem_map.mp mem
  obtain ⟨old,m,equal,paid⟩ := origin a.history.1 es rs prior item
  have same : old.target = (queries s req i).key := equal.symm.trans target
  refine ⟨old,m,same,c,account,read,?_,bound,report⟩
  rw [same] at paid
  exact (congrArg (fun y => y.schedule.paid) shape).trans paid

end Obligations.Audit.BatchChronology
