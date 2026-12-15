import Audit.BookEarnestDates
namespace Obligations.Audit.BookEarnest
open EarnestMoney
open Surety (Moment)
variable {K P : Type}

def alternatives (ts : List Moment) :=
  (pool ts).bind fun w => (pool ts).map fun h => Evidence.mk w h

theorem pair_in (ts : List Moment) (x y : Source) (a : x ∈ pool ts) (b : y ∈ pool ts) :
    Evidence.mk x y ∈ alternatives ts := by
  unfold alternatives
  generalize pool ts = xs at *
  suffices ∀ ys : List Source, x ∈ ys →
      Evidence.mk x y ∈ ys.bind (fun w => xs.map (fun h => Evidence.mk w h)) from this xs a
  intro ys
  induction ys with
  | nil => simp
  | cons z zs ih =>
    intro h
    rw [List.bind]
    rcases List.mem_cons.mp h with e|m
    · subst z; exact List.mem_append_of_mem_left _ (List.mem_map.mpr ⟨y,b,rfl⟩)
    exact List.mem_append_of_mem_right _ (ih m)

theorem reads (e : Evidence) (t : Moment) :
    e.writtenAt t = (view e.writing t).isSome ∧
    e.meaningAt t = (view e.finding t).getD ((view e.writing t).getD .unclear) := by
  constructor
  · cases h : e.writing with
    | none => simp [Evidence.writtenAt,h,Option.any,view,Option.filter]
    | some p => cases a : t.before p.1 <;> simp [Evidence.writtenAt,h,a,Option.any,view,Option.filter]
  unfold Evidence.meaningAt view
  cases e.finding.filter (fun x => !t.before x.1) <;> rfl

theorem compressed (ts : List Moment) (e : Evidence) :
    ∃ a ∈ alternatives ts, ∀ t ∈ ts,
      a.writtenAt t = e.writtenAt t ∧ a.meaningAt t = e.meaningAt t := by
  obtain ⟨x,ax,vx⟩ := finite ts e.writing
  obtain ⟨y,ay,vy⟩ := finite ts e.finding
  refine ⟨_,pair_in ts x y ax ay,?_⟩
  intro t ht
  simp only [(reads ..).1,(reads ..).2,vx t ht,vy t ht,and_self]

open Lean in
elab "earnestImpl%" id:ident : term => do
  let n := Name.num `_private.Obligations.EarnestMoney 0 ++ `Obligations.EarnestMoney ++ id.getId
  return mkConst n

abbrev qualify := earnestImpl% File.qualify

theorem stable [DecidableEq K] [DecidableEq P] (f : EarnestMoney.File K P) (cut t : Moment)
    (e a : Evidence) (w : a.writtenAt t = e.writtenAt t) (v : a.meaningAt t = e.meaningAt t) :
    ({f with evidence := a}).assessThrough cut t = ({f with evidence := e}).assessThrough cut t := by
  have eq (n : Nat) :
      qualify {f with evidence := a} n t = qualify {f with evidence := e} n t := by
    let output : Bool → Meaning → Except Issue (Qualification K P) := fun (written : Bool) (meaning : Meaning) => do
      if f.giver = f.taker then throw Issue.parties
      let kind ← classify n f.purpose meaning
      let earnest := kind == .earnest
      let bound := match f.purpose with | .price => BoundParties.both | .conclude .. => f.preliminaryPromisors
      return Qualification.mk kind n written (if earnest then some f.contract else none)
        (if earnest then some ⟨f.contract,f.giver,f.taker,f.purpose,bound⟩ else none)
    change output (a.writtenAt t) (a.meaningAt t) = output (e.writtenAt t) (e.meaningAt t)
    rw [w,v]
  have same (x : Evidence) : ({f with evidence := x}).book cut = f.book cut := rfl
  have rows (x : Evidence) : ({f with evidence := x}).issued = f.issued := rfl
  simp only [File.assessThrough,same,rows]
  cases f.book cut <;> simp [bind,Except.bind,eq]

end Obligations.Audit.BookEarnest
