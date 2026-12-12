import Audit.BalanceHistory

namespace Obligations.Audit.BalanceLinks
open Consistency Composition LocalVariants ParagraphFields RegistrySearch
open SettlementPaths (Date Field)
open BalanceHistory (File)
open Surety (Moment)

structure Address (I : Type) where
  claim : I
  date : Moment
  field : Field

abbrev App (I K : Type) := Use (File I) Unit K (fun _ => Option Nat)

variable {I K J : Type} [DecidableEq I]
  (old : List SettlementSeries.Receipt) (xs : File I)
  (rs : I → SettlementReview.Record) (n : I → Option Nat)
  (uses : J → App I K) (dates : J → Moment)
  (addr : K → Address I) (a : Date)

def projection : Projection Unit Unit (File I) Unit := ⟨fun _ => xs,id⟩

def table (k : K) :=
  BalanceHistory.schedule xs n (addr k).claim (addr k).date (addr k).field

abbrev LocalResult := RegistryModel.Result (RegistryArchive.dated uses dates)

/-- Каждая заявленная ячейка должна иметь действующий источник.
Внутренний none в значении поля обозначает явный пробел. -/
def Complete (out : LocalResult uses dates) :=
  (∀ k, ∃ j x, (RegistryArchive.dated uses dates j).applies (projection xs a) ∧
    out.2 j = some x ∧ (uses j).encode x k = some (out.1 k)) ∧
  (∀ j x, out.2 j = some x → ∀ k v, (uses j).encode x k = some v →
    (dates j).before (addr k).date = false)

def agree (left : BalanceHistory.Results xs rs n) (right : LocalResult uses dates) :=
  Complete xs uses dates addr a right ∧ ∀ k,
    right.1 k = (left (addr k).claim (addr k).date).1 (addr k).field

def model := Composition.model (BalanceHistory.model old xs rs n)
  (RegistryArchive.model old uses dates) Projection.identity (projection xs)
  (agree xs rs n uses dates addr)

variable (mask : J → K → Bool)

def Footprint := ∀ j x k, ((uses j).encode x k).isSome = mask j k

def Covered :=
  (∀ k, ∃ j, (RegistryArchive.dated uses dates j).applies (projection xs a) ∧ mask j k = true) ∧
  ∀ j, (RegistryArchive.dated uses dates j).applies (projection xs a) →
    ∀ k, mask j k = true → (dates j).before (addr k).date = false

theorem coverage (foot : Footprint uses mask) (out : LocalResult uses dates)
    (w : Witness (RegistryArchive.model old uses dates) (projection xs a) out) :
    Complete xs uses dates addr a out ↔ Covered xs uses dates addr a mask := by
  constructor
  · rintro ⟨all,timely⟩
    constructor
    · intro k
      obtain ⟨j,x,active,_,h⟩ := all k
      exact ⟨j,active,by rw [← foot j x k,h]; rfl⟩
    · intro j active k hit
      obtain ⟨x,eq,_⟩ := (w.1 j).1 active
      rw [← foot j x k] at hit
      cases h : (uses j).encode x k with
      | none => rw [h] at hit; contradiction
      | some v => exact timely j x eq k v h
  · rintro ⟨all,timely⟩
    constructor
    · intro k
      obtain ⟨j,active,hit⟩ := all k
      obtain ⟨x,eq,_,ext⟩ := (w.1 j).1 active
      rw [← foot j x k] at hit
      cases h : (uses j).encode x k with
      | none => rw [h] at hit; contradiction
      | some v => exact ⟨j,x,active,eq,h.trans (congrArg some (ext k v h).symm)⟩
    · intro j x eq k v h
      have active : (RegistryArchive.dated uses dates j).applies (projection xs a) := by
        apply Classical.byContradiction
        intro off
        have no := (w.1 j).2 off
        rw [no] at eq
        contradiction
      exact timely j active k (by rw [← foot j x k,h]; rfl)

theorem past (cover : Covered xs uses dates addr a mask) (k : K) :
    a.cut.before (addr k).date = false := by
  obtain ⟨j,h,m⟩ := cover.1 k
  exact DatedObservations.le_trans (cover.2 j h k m) h.1

theorem criterion (foot : Footprint uses mask) :
    (∃ o, Witness (model old xs rs n uses dates addr) a o) ↔
      (∃ left, Witness (BalanceHistory.model old xs rs n) a left) ∧
      Covered xs uses dates addr a mask ∧
      ∀ j, accepts (RegistryArchive.dated uses dates j) (projection xs a) (table xs n addr) := by
  constructor
  · rintro ⟨⟨left,right⟩,w⟩
    obtain ⟨l,r,complete,eq⟩ := (Composition.witness_iff ..).mp w
    have cover := (coverage old xs uses dates addr a mask foot right r).mp complete
    have same : right.1 = table xs n addr := by
      funext k
      refine (eq k).trans ?_
      exact congrFun (BalanceHistory.determined old xs rs n a left l _ _
        (past xs uses dates addr a mask cover k)) (addr k).field
    refine ⟨⟨left,l⟩,cover,?_⟩
    rw [← same]
    exact (RegistryModel.witness_iff _ (fun b => RegistryArchive.Clean old b ∧
      RegistryArchive.Ready uses dates b) _ _).mp ⟨right.2,r⟩
  · rintro ⟨⟨left,l⟩,cover,all⟩
    obtain ⟨locals,r⟩ := (RegistryModel.witness_iff _ (fun b => RegistryArchive.Clean old b ∧
      RegistryArchive.Ready uses dates b) _ _).mpr all
    let right : LocalResult uses dates := (table xs n addr,locals)
    refine ⟨(left,right),(Composition.witness_iff ..).mpr ⟨l,r,
      (coverage old xs uses dates addr a mask foot right r).mpr cover,?_⟩⟩
    intro k
    exact (congrFun (BalanceHistory.determined old xs rs n a left l _ _
      (past xs uses dates addr a mask cover k)) (addr k).field).symm

variable [∀ j, Decidable ((RegistryArchive.dated uses dates j).applies (projection xs a))]
  (claims : List I) (ids : List J) (keys : List K)
  (seed : ∀ j, Evidence (RegistryArchive.dated uses dates j) (projection xs a))

def sourced (k : K) :=
  ids.any fun j => decide ((RegistryArchive.dated uses dates j).applies (projection xs a)) && mask j k

def timely (j : J) :=
  if (RegistryArchive.dated uses dates j).applies (projection xs a) then
    keys.all fun k => !(mask j k && (dates j).before (addr k).date)
  else true

def matchesRow (o : K → Option Nat) (r : Report K (fun _ => Option Nat)) :=
  keys.all fun k => match r k with
  | none => true
  | some v => decide (o k = v)

def matchesUse (j : J) :=
  (menu (RegistryArchive.dated uses dates j) (projection xs a) (seed j)).any fun p =>
    [false,true].any fun b => matchesRow keys (table xs n addr) (p b)

def review :=
  BalanceHistory.check old xs rs n a claims &&
  keys.all (sourced xs uses dates a mask ids) &&
  ids.all (timely xs uses dates addr a mask keys) &&
  ids.all (matchesUse xs n uses dates addr a keys seed)

variable (roster : ∀ i, i ∈ claims) (cover : ∀ j, j ∈ ids) (fields : ∀ k, k ∈ keys)

theorem row_iff (o : K → Option Nat) (r : Report K (fun _ => Option Nat)) :
    matchesRow keys o r = true ↔ extendsReport o r := by
  rw [matchesRow,List.all_eq_true]
  constructor
  · intro test k v h
    have e := test k (fields k)
    simpa [h] using e
  · intro ext k _
    cases e : r k with
    | none => rfl
    | some v => exact decide_eq_true (ext k v e)

theorem matches_iff (j : J)
    (ok : validUse (RegistryArchive.dated uses dates j) (projection xs a)) :
    matchesUse xs n uses dates addr a keys seed j = true ↔
      accepts (RegistryArchive.dated uses dates j) (projection xs a) (table xs n addr) := by
  rw [(menu_exact _ _ (seed j) ok).1,matchesUse,List.any_eq_true]
  simp only [List.any_eq_true,row_iff keys fields]
  constructor
  · rintro ⟨p,h,b,_,ext⟩; exact ⟨p,h,b,ext⟩
  · rintro ⟨p,h,b,ext⟩; exact ⟨p,h,b,by cases b <;> decide,ext⟩

theorem linked_iff :
    (keys.all (sourced xs uses dates a mask ids) = true ∧
      ids.all (timely xs uses dates addr a mask keys) = true) ↔
    Covered xs uses dates addr a mask := by
  simp only [sourced,List.all_eq_true,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨src,datesOk⟩
    constructor
    · intro k
      obtain ⟨j,_,onDate,hit⟩ := src k (fields k)
      exact ⟨j,onDate,hit⟩
    · intro j active k hit
      have all := datesOk j (cover j)
      rw [timely,if_pos active,List.all_eq_true] at all
      simpa [hit] using all k (fields k)
  · rintro ⟨src,datesOk⟩
    constructor
    · intro k _
      obtain ⟨j,onDate,hit⟩ := src k
      exact ⟨j,cover j,onDate,hit⟩
    · intro j _
      unfold timely
      split
      · rename_i active
        apply List.all_eq_true.mpr
        intro k _
        cases hit : mask j k with
        | false => rfl
        | true => simp [datesOk j active k hit]
      · rfl

theorem review_iff (foot : Footprint uses mask)
    (ready : RegistryArchive.Ready uses dates (projection xs a)) :
    review old xs rs n uses dates addr a mask claims ids keys seed = true ↔
      (model old xs rs n uses dates addr).admissible a ∧
      ∃ o, Witness (model old xs rs n uses dates addr) a o := by
  have eq := linked_iff xs uses dates addr a mask ids keys cover fields
  rw [criterion old xs rs n uses dates addr a mask foot]
  simp only [review,Bool.and_eq_true,BalanceHistory.check_iff _ _ _ _ _ _ roster,and_assoc]
  constructor
  · rintro ⟨ok,w,src,time,test⟩
    have clean : RegistryArchive.Clean old (projection xs a) := ⟨ok.1,ok.2.1⟩
    refine ⟨⟨ok,clean,ready⟩,w,eq.mp ⟨src,time⟩,?_⟩
    intro j
    exact (matches_iff xs n uses dates addr a keys seed fields j
      (RegistryArchive.valid _ _ _ _ clean ready j)).mp (List.all_eq_true.mp test j (cover j))
  · rintro ⟨⟨ok,clean,_⟩,w,covered,all⟩
    obtain ⟨src,time⟩ := eq.mpr covered
    refine ⟨ok,w,src,time,List.all_eq_true.mpr ?_⟩
    intro j _
    exact (matches_iff xs n uses dates addr a keys seed fields j
      (RegistryArchive.valid _ _ _ _ clean ready j)).mpr (all j)

end Obligations.Audit.BalanceLinks
