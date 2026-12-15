import Audit.PriceObservations
import Audit.IdentityOne

namespace Obligations.Audit.PriceLabels
open ClaimTransfer PriceObservations
open Surety (Moment)
variable {P I : Type} [DecidableEq P] [DecidableEq I]

def Unique {α : Type} (key : α → String) : List α → Prop
  | [] => True
  | x :: xs => (∀ y ∈ xs, key y ≠ key x) ∧ Unique key xs

theorem join {α : Type} (key : α → String) (xs ys : List α)
    (left : Unique key xs) (right : Unique key ys)
    (apart : ∀ x ∈ xs, ∀ y ∈ ys, key y ≠ key x) : Unique key (xs ++ ys) := by
  induction xs with
  | nil => exact right
  | cons x xs ih =>
    refine ⟨?_,ih left.2 (fun z m => apart z (.tail _ m))⟩
    have split (zs : List α) (y : α) : y ∈ zs ++ ys → y ∈ zs ∨ y ∈ ys := by
      induction zs with
      | nil => simp
      | cons a t h =>
        intro m
        rcases List.mem_cons.mp m with rfl | old
        · exact .inl (.head _)
        exact (h old).imp_left (.tail _)
    intro y m
    rcases split xs y m with a | b
    · exact left.1 y a
    exact apart x (.head _) y b

theorem insert (r : Row P I) (rs : List (Row P I)) (prior : Unique Entry.id rs)
    (fresh : ∀ y ∈ rs, y.id ≠ r.id) : Unique Entry.id (insertRow r rs) := by
  induction rs with
  | nil => simp [insertRow,Unique]
  | cons x xs ih =>
    rw [insertRow]
    split
    · exact ⟨fresh,prior⟩
    refine ⟨?_,ih prior.2 (fun y m => fresh y (.tail _ m))⟩
    intro y m
    rcases (VisiblePayments.inserted ..).mp m with rfl | old
    · exact (fresh x (.head _)).symm
    exact prior.1 y old

def code (x : PricePoint) := x.label ++ x.key

theorem injective (x y : PricePoint) (same : code x = code y) : x.leg = y.leg ∧ x.key = y.key := by
  let lab (leg : PriceLeg) := (PricePoint.mk leg "" ⟨0,0⟩ 0).label
  have left (a b : String) : (a ++ b).data = a.data ++ b.data := rfl
  have eq := congrArg String.data same
  simp only [code,left] at eq
  have take (z : PricePoint) : (z.label.data ++ z.key.data).take 2 = z.label.data.take 2 := by
    cases z with
    | mk leg key time amount => cases leg <;> rfl
  have short := congrArg (List.take 2) eq
  rw [take,take] at short
  have legs : x.leg = y.leg := by
    have distinct (a b : PriceLeg) (h : (lab a).data.take 2 = (lab b).data.take 2) : a = b := by
      dsimp only [lab] at h
      revert h
      cases a <;> cases b <;> decide
    exact distinct _ _ short
  have label : x.label = y.label := by simp [PricePoint.label,legs]
  rw [label] at eq
  have k := List.append_cancel_left eq
  refine ⟨legs,?_⟩
  exact congrArg String.mk k

def eligible (x : PricePoint) := x.leg != .identity || decide (0 < x.amount)
variable (c : Denominated P I) (cut : Moment) (g : Option GrantedPart)

theorem row (r : Row P I) (st : Account String P c.chain.base.claim.quantity) :
    let xs := c.points g r.id r.time st
    Unique code (xs.filter eligible) ∧ ∀ x ∈ xs, x.key = r.id ∧ x.leg ≠ .identity := by
  unfold Denominated.points
  split
  · simp [Unique,List.filter,eligible]
  · have ret : (PriceLeg.retained != .identity) = true := rfl
    simp [Unique,List.filter,eligible,ret]
    intro bad
    have eq := (injective _ _ bad).1
    contradiction

theorem cashKeys (rs : List (Row P I)) (xs : List PricePoint) (ok : c.paymentPoints g rs = .ok xs)
    (x : PricePoint) (m : x ∈ xs) : x.leg ≠ .identity ∧ ∃ r ∈ rs, x.key = r.id := by
  obtain ⟨r,h,point⟩ := (rows c g rs xs ok x).mp m
  unfold atRow at point
  split at point
  · contradiction
  rename_i st _
  have both := (row c g r st.account).2 x point
  exact ⟨both.2,r,h,both.1⟩

theorem cashUnique (rs : List (Row P I)) (xs : List PricePoint) (ok : c.paymentPoints g rs = .ok xs)
    (distinct : Unique Entry.id rs) : Unique code (xs.filter eligible) := by
  induction rs generalizing xs with
  | nil => cases ok; trivial
  | cons r rs ih =>
    cases h : c.chain.atTime r.time with
    | error => simp [Denominated.paymentPoints,h,bind,Except.bind] at ok
    | ok st =>
      cases e : c.paymentPoints g rs with
      | error => simp [Denominated.paymentPoints,h,e,bind,Except.bind] at ok
      | ok ys =>
        simp [Denominated.paymentPoints,h,e,bind,Except.bind,pure,Except.pure] at ok
        subst xs
        have app (zs : List PricePoint) :
            (zs ++ ys).filter eligible = zs.filter eligible ++ ys.filter eligible := by
          induction zs with
          | nil => rfl
          | cons z zs sub => cases a : eligible z <;> simp [List.filter,a,sub]
        rw [app]
        refine join _ _ _ (row c g r st.account).1 (ih ys e distinct.2) ?_
        intro x m y n same
        have xkey := ((row c g r st.account).2 x (List.mem_filter.mp m).1).1
        obtain ⟨_,q,mem,key⟩ := cashKeys c g rs ys e y (List.mem_filter.mp n).1
        exact distinct.1 q mem (key.symm.trans ((injective _ _ same).2.trans xkey))

theorem transfers (ts : List (Stage String P)) (ok : c.chain.transfersAt cut = .ok ts) :
    Unique code ((ts.map Stage.identityPoint).filter eligible) := by
  have eq (rs : List (Stage String P)) :
      (rs.map Stage.identityPoint).filter eligible =
        (rs.filter (fun x => decide (0 < x.byIdentity))).map Stage.identityPoint := by
    induction rs with
    | nil => rfl
    | cons x rs ih =>
      have test : eligible x.identityPoint = decide (0 < x.byIdentity) := rfl
      cases h : decide (0 < x.byIdentity) <;> simp [List.filter,test,h,ih]
  have bound := IdentityOne.single c.chain cut ts ok
  rw [eq]
  generalize ts.filter _ = ys at bound ⊢
  cases ys with
  | nil => trivial
  | cons y ys =>
    cases ys with
    | nil => simp [Unique]
    | cons => simp at bound

theorem distinct (xs : List PricePoint) (ok : c.observations cut g = .ok xs) :
    Unique code (xs.filter eligible) := by
  unfold Denominated.observations at ok
  obtain ⟨rs,rows,h⟩ := (FileFlow.bind_ok ..).mp ok
  obtain ⟨ps,points,h⟩ := (FileFlow.bind_ok ..).mp h
  have distinctRows : Unique Entry.id rs :=
    VisiblePayments.preservesKeys _ _ _ _ _ trivial insert _ _ rows
  have payments := cashUnique c g rs ps points distinctRows
  split at h
  · obtain ⟨ts,seen,last⟩ := (FileFlow.bind_ok ..).mp h
    cases last
    have app (zs : List PricePoint) :
        (zs ++ ts.map Stage.identityPoint).filter eligible =
          zs.filter eligible ++ (ts.map Stage.identityPoint).filter eligible := by
      induction zs with
      | nil => rfl
      | cons z zs sub => cases a : eligible z <;> simp [List.filter,a,sub]
    rw [app]
    refine join _ _ _ payments (transfers c cut ts seen) ?_
    intro x m y n same
    have no := (cashKeys c g rs ps points x (List.mem_filter.mp m).1).1
    obtain ⟨stage,_,rfl⟩ := List.mem_map.mp (List.mem_filter.mp n).1
    exact no (injective _ _ same).1.symm
  cases h
  exact payments

end Obligations.Audit.PriceLabels
