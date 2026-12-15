import Audit.BatchParagraphs

namespace Obligations.Audit.BatchFields
open Consistency Composition Discharge Damages BatchLiability BatchParagraphs
open Surety (Moment)
variable {I P : Type} [DecidableEq P]

abbrev Key (P : Type) := Target String P × Moment
abbrev Row (P : Type) := Output P × Loss
abbrev Table (P : Type) := Key P → Option (Row P)

def key (q : Query P) : Key P := (q.key,q.cut)
def row (o : Outcome I P) (i : I) : Row P := (o.views i,o.losses i)

variable (qs : I → Query P) (o : Outcome I P)

/-- Отсутствие запроса оставляет ячейку пустой. -/
def records (t : Table P) := ∀ k r, t k = some r ↔ ∃ i, key (qs i) = k ∧ row o i = r

def agrees := ∀ i j, key (qs i) = key (qs j) → row o i = row o j

theorem records_iff : (∃ t, records qs o t) ↔ agrees qs o := by
  constructor
  · rintro ⟨t,h⟩ i j same
    exact Option.some.inj (((h _ _).mpr ⟨i,same,rfl⟩).symm.trans ((h _ _).mpr ⟨j,rfl,rfl⟩))
  letI := Classical.propDecidable
  intro ok
  let t : Table P := fun k => if h : ∃ i, key (qs i) = k then some (row o h.choose) else none
  refine ⟨t,fun k r => ?_⟩
  dsimp only [t]
  split
  · rename_i h
    constructor
    · exact fun eq => ⟨_,h.choose_spec,Option.some.inj eq⟩
    · rintro ⟨i,e,rfl⟩
      exact congrArg some (ok _ _ (h.choose_spec.trans e.symm))
  · rename_i h
    constructor
    · intro e; cases e
    · rintro ⟨i,e,_⟩
      exact False.elim (h ⟨i,e⟩)

theorem table_unique (t u : Table P) (x : records qs o t) (y : records qs o u) : t = u := by
  funext k
  have eq (r : Row P) := (x k r).trans (y k r).symm
  cases a : t k with
  | some r => exact ((eq r).mp a).symm
  | none =>
    cases b : u k with
    | none => rfl
    | some r => exact a.symm.trans ((eq r).mpr b)

variable (cut : Moment) (a : Assessment (Input P) Unit)

def model :=
  let m := BatchParagraphs.model qs cut
  {m with possible := fun b (x : Outcome I P × Table P) => m.possible b x.1 ∧ records qs x.1 x.2
          satisfies := fun (x : Outcome I P × Table P) => m.satisfies x.1}

theorem exact (t : Table P) : Witness (model qs cut) a (o,t) ↔
    Witness (BatchParagraphs.model qs cut) a o ∧ records qs o t :=
  ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩

theorem determined (x y : Outcome I P × Table P)
    (hx : Witness (model qs cut) a x) (hy : Witness (model qs cut) a y) : x = y := by
  rcases x with ⟨o,t⟩
  rcases y with ⟨p,u⟩
  obtain ⟨w,r⟩ := (exact ..).mp hx
  obtain ⟨v,s⟩ := (exact ..).mp hy
  cases BatchParagraphs.determined _ _ _ _ _ w v
  exact Prod.ext rfl (table_unique _ _ _ _ r s)

theorem conflict (w : Witness (BatchParagraphs.model qs cut) a o) :
    (¬ ∃ x, Witness (model qs cut) a x) ↔
      ∃ i j, key (qs i) = key (qs j) ∧ row o i ≠ row o j := by
  constructor
  · intro no
    apply Classical.byContradiction
    intro absent
    have same : agrees qs o := by
      intro i j e
      apply Classical.byContradiction
      intro neq
      exact absent ⟨i,j,e,neq⟩
    obtain ⟨t,r⟩ := (records_iff ..).mpr same
    exact no ⟨(o,t),(exact qs o cut a t).mpr ⟨w,r⟩⟩
  · rintro ⟨i,j,e,neq⟩ ⟨⟨p,t⟩,h⟩
    obtain ⟨v,r⟩ := (exact ..).mp h
    cases BatchParagraphs.determined _ _ _ _ _ w v
    exact neq ((records_iff ..).mp ⟨t,r⟩ i j e)

/-- Источник задаёт условия и документы для обязанности на дату.
Метка запроса не участвует в подборе исходных фактов. -/
structure Source (P : Type) where
  terms : Key P → DefaultInterest.Account String P
  file : Key P → File String P
  order : Key P → Nat → Nat

def sourced (s : Source P) := ∀ i, let k := key (qs i)
  (qs i).terms = s.terms k ∧ (qs i).file = s.file k ∧ (qs i).order = s.order k

theorem same_loss (w : Witness (BatchParagraphs.model qs cut) a o)
    (i j : I) (file : (qs i).file = (qs j).file) (time : (qs i).cut = (qs j).cut) :
    o.losses i = o.losses j := by
  have ev := ((BatchParagraphs.exact ..).mp w).2
  obtain ⟨h,b,v,r⟩ := ev i
  obtain ⟨g,c,z,s⟩ := ev j
  obtain ⟨u,m⟩ := measured _ _ _ _ b v
  obtain ⟨t,n⟩ := measured _ _ _ _ c z
  rw [file,time] at u m
  rw [Except.ok.inj (u.symm.trans t)] at m
  exact r.trans ((Except.ok.inj (m.symm.trans n)).trans s.symm)

theorem shared (s : Source P) (facts : sourced qs s)
    (w : Witness (BatchParagraphs.model qs cut) a o) : agrees qs o := by
  intro i j e
  have time : (qs i).cut = (qs j).cut := congrArg Prod.snd e
  obtain ⟨terms,file,order⟩ := facts i
  rw [e] at terms file order
  have eq : qs i = qs j := by
    have t := terms.trans (facts j).1.symm
    have f := file.trans (facts j).2.1.symm
    have d := order.trans (facts j).2.2.symm
    generalize qs i = x, qs j = y at t f d time ⊢
    cases x; cases y
    simp only [Query.mk.injEq]
    exact ⟨t,f,time,d⟩
  have all := ((BatchParagraphs.exact ..).mp w).1.2.2
  have left := all i
  rw [eq] at left
  exact Prod.ext (unique _ _ _ _ _ left (all j)) (same_loss qs o cut a w i j (congrArg Query.file eq) time)

theorem realizable (s : Source P) (facts : sourced qs s) :
    JointlyRealizable (model qs cut) := by
  intro b ok
  obtain ⟨p,h⟩ := BatchParagraphs.realizable qs cut b ok
  obtain ⟨t,r⟩ := (records_iff qs p).mpr (shared qs p cut b s facts h)
  exact ⟨(p,t),(exact qs p cut b t).mpr ⟨h,r⟩⟩

end Obligations.Audit.BatchFields
