import Audit.BatchFields

namespace Obligations.Audit.BatchIdentityFields
open Consistency Composition Discharge Damages BatchLiability BatchParagraphs BatchFields
open Surety (Moment)
variable {I P : Type} [DecidableEq P]

theorem reference (l : Setoff.Result P) (known : Moment) (q : Query P)
    (v : Output P) (ans : answers l known q v) :
    ∃ d, l.book.findDuty q.key = .ok d ∧ q.terms.ref = d.case.schedule.ref ∧
      q.file.ref = d.case.schedule.ref ∧ v.2.ref = d.case.schedule.ref := by
  obtain ⟨_,h,⟨file,c,hist,bound⟩,valid,w⟩ := ans
  cases found : l.book.findDuty q.key with
  | error err => simp [Book.history,found,bind,Except.bind] at hist
  | ok d =>
    have shape := (Book.history_preserves_facts _ _ _ _ _ _ found hist).2
    have ref : c.schedule.ref = d.case.schedule.ref := congrArg (fun z => z.schedule.ref) shape
    have both : q.terms.ref = c.schedule.ref ∧ h.account.ref = q.terms.ref := by
      by_cases first : q.terms.ref = c.schedule.ref <;> cases second : q.terms.baseDuringDelay.isSome <;>
        simp [Delay.Case.bindAccount,first,second,bind,Except.bind,pure,Except.pure,throw,MonadExceptOf.throw] at bound
      refine ⟨first,?_⟩
      rw [first]
      exact (congrArg DefaultInterest.Account.ref bound).symm
    have account := both.2.trans (both.1.trans ref)
    have f : h.file.ref = h.account.ref := valid.1
    have r : v.2.ref = h.account.ref := congrArg DefaultInterest.Claims.ref w.1.1
    exact ⟨d,rfl,both.1.trans ref,(congrArg File.ref file.symm).trans (f.trans account),r.trans account⟩

theorem across_dates (qs : I → Query P) (cut : Moment) (a : Assessment (Input P) Unit)
    (o : Outcome I P) (w : Witness (BatchParagraphs.model qs cut) a o)
    (i j : I) (same : (qs i).key = (qs j).key) :
    (qs i).terms.ref = (qs j).terms.ref ∧ (qs i).file.ref = (qs j).file.ref ∧
      (o.views i).2.ref = (o.views j).2.ref := by
  have all := ((BatchParagraphs.exact ..).mp w).1.2.2
  obtain ⟨d,x,t,f,r⟩ := reference _ _ _ _ (all i)
  obtain ⟨e,y,u,g,s⟩ := reference _ _ _ _ (all j)
  rw [same] at x
  cases Except.ok.inj (x.symm.trans y)
  exact ⟨t.trans u.symm,f.trans g.symm,r.trans s.symm⟩

/-- Единое дело эпизода на всех датах при одном горизонте сведений. -/
structure Archive (P : Type) where
  terms : Ref String P → DefaultInterest.Account String P
  file : Ref String P → File String P
  order : Ref String P → Nat → Nat
  identifies : ∀ r, (terms r).ref = r
  documents : ∀ r, (file r).ref = r

abbrev Request (P : Type) := Ref String P × Moment
variable (s : Archive P) (req : I → Request P) (cut : Moment)

def query (x : Request P) : Query P := ⟨s.terms x.1,s.file x.1,x.2,s.order x.1⟩
def queries (i : I) := query s (req i)

theorem identity (a : Assessment (Input P) Unit) (o : Outcome I P)
    (w : Witness (BatchParagraphs.model (queries s req) cut) a o)
    (i j : I) (same : key (queries s req i) = key (queries s req j)) :
    req i = req j := by
  have refs := (across_dates _ _ _ _ w i j (congrArg Prod.fst same)).1
  exact Prod.ext (((s.identifies _).symm.trans refs).trans (s.identifies _)) (congrArg (fun k : Key P => k.2) same)

theorem consistent (a : Assessment (Input P) Unit) (o : Outcome I P)
    (w : Witness (BatchParagraphs.model (queries s req) cut) a o) :
    agrees (queries s req) o := by
    intro i j e
    have eq : queries s req i = queries s req j := congrArg (query s) (identity s req cut a o w i j e)
    have all := ((BatchParagraphs.exact ..).mp w).1.2.2
    have left := all i
    rw [eq] at left
    exact Prod.ext (unique _ _ _ _ _ left (all j))
      (same_loss _ _ _ _ w i j (congrArg Query.file eq) (congrArg Query.cut eq))

theorem realizable : JointlyRealizable (BatchFields.model (queries s req) cut) := by
  intro a valid
  obtain ⟨o,w⟩ := BatchParagraphs.realizable (queries s req) cut a valid
  have agreement := consistent s req cut a o w
  obtain ⟨t,r⟩ := (records_iff _ _).mpr agreement
  exact ⟨(o,t),(BatchFields.exact _ o cut a t).mpr ⟨w,r⟩⟩

variable {J : Type} (other : J → Request P) (a : Assessment (Input P) Unit)

def combine {X : Type} (f : I → X) (g : J → X) : I ⊕ J → X
  | .inl i => f i
  | .inr j => g j

/-- Объединение двух независимых выборок из одного архива. -/
theorem merge (x : Outcome I P × Table P) (y : Outcome J P × Table P)
    (hx : Witness (BatchFields.model (queries s req) cut) a x)
    (hy : Witness (BatchFields.model (queries s other) cut) a y) :
    ∃ z, Witness (BatchFields.model (queries s (combine req other)) cut) a z ∧
      ∀ k r, z.2 k = some r ↔ x.2 k = some r ∨ y.2 k = some r := by
  obtain ⟨⟨l,v,f⟩,t⟩ := x
  obtain ⟨⟨m,u,g⟩,b⟩ := y
  obtain ⟨wx,rx⟩ := (BatchFields.exact ..).mp hx
  obtain ⟨wy,ry⟩ := (BatchFields.exact ..).mp hy
  obtain ⟨⟨run,c,e⟩,p⟩ := (BatchParagraphs.exact ..).mp wx
  obtain ⟨⟨step,_,d⟩,q⟩ := (BatchParagraphs.exact ..).mp wy
  have eq : l = m := Except.ok.inj (run.symm.trans step)
  subst m
  let both := combine req other
  let o : Outcome (I ⊕ J) P := ⟨l,combine v u,combine f g⟩
  have w : Witness (BatchParagraphs.model (queries s both) cut) a o := by
    refine (BatchParagraphs.exact ..).mpr ⟨⟨run,c,?_⟩,?_⟩
    · rintro (i|j)
      · exact e i
      · exact d j
    · rintro (i|j)
      · exact p i
      · exact q j
  have agree := consistent s both cut a o w
  obtain ⟨z,r⟩ := (records_iff _ _).mpr agree
  refine ⟨(o,z),(BatchFields.exact _ o cut a z).mpr ⟨w,r⟩,?_⟩
  intro k value
  change z k = some value ↔ t k = some value ∨ b k = some value
  rw [r,rx,ry]
  constructor
  · rintro ⟨i|j,h⟩
    · exact Or.inl ⟨i,h⟩
    · exact Or.inr ⟨j,h⟩
  · rintro (⟨i,h⟩|⟨j,h⟩)
    · exact ⟨.inl i,h⟩
    · exact ⟨.inr j,h⟩

end Obligations.Audit.BatchIdentityFields
