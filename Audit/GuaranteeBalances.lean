import Audit.BalanceLinks

namespace Obligations.Audit.GuaranteeBalances
open Consistency Composition BalanceLinks BalanceHistory LocalVariants
open GuaranteeResponseConsistency.Liability (Account)
open VariantEnumeration (charge)
open SettlementPaths (Date)
open Surety (Moment)

variable {I T : Type} [DecidableEq I] [DecidableEq T]
  (old : List SettlementSeries.Receipt) (xs : File I)
  (h : I → Account) (choice : I → Bool) (date : T → Moment) (a : Date)

def records (i : I) := SettlementReview.Record.charge (h i)
def debt (i : I) := (charge (h i) (choice i)).2
def amounts (i : I) := some (debt h choice i)
def dates (j : I × T) := date j.2

abbrev Key (I T : Type) := (I × T) × Bool

def addr (k : Key I T) : Address I :=
  ⟨k.1.1,date k.1.2,if k.2 then .closing else .opening⟩

def mask (j : I × T) (k : Key I T) := decide (j = k.1)

/-- Пересчёт по тому же основанию, без новых начислений. К ранее
зачтённой сумме прибавляем только погашенную часть новых поступлений. -/
def updated (i : I) (ys : File I) : Account :=
  {h i with credited := (h i).credited + min (amount ys i) (debt h choice i)}

def uses (j : I × T) : App I (Key I T) :=
  ⟨⟨.security,21⟩,PUnit.unit,fun _ => True,
    fun b => ⟨updated h choice j.1 b.history,b.cut,b.knownThrough,()⟩,
    fun x k => if j = k.1 then some (some (if k.2 then x.2 else x.1 - (h j.1).credited))
      else none⟩

theorem foot : Footprint (uses (T := T) h choice) mask := by
  intro j x k
  by_cases e : j = k.1 <;> simp [uses,mask,e]

theorem ready : RegistryArchive.Ready (uses h choice) (dates date) (projection xs a) := by
  intro j _ _
  refine ⟨trivial,?_⟩
  intro x y _ _ eq
  change x = y at eq
  rw [eq]

theorem revised (i : I) (ys : File I) :
    charge (updated h choice i ys) (choice i) =
      ((charge (h i) (choice i)).1, debt h choice i - min (amount ys i) (debt h choice i)) := by
  apply Prod.ext
  · rfl
  · exact (Nat.sub_sub (charge (h i) (choice i)).1 (h i).credited
      (min (amount ys i) (debt h choice i))).symm

def answer (j : I × T) :=
  charge (updated h choice j.1 (RegistryArchive.prepared (projection xs a) (dates date j)).history)
    (choice j.1)

theorem chosen (clean : RegistryArchive.Clean old (projection xs a)) (j : I × T)
    (active : (RegistryArchive.dated (uses h choice) (dates date) j).applies (projection xs a)) :
    let u := RegistryArchive.dated (uses h choice) (dates date) j
    Witness (Paragraphs.instanceAt u.number u.args).model (u.inputs (projection xs a))
      (answer xs h choice date a j) ∧
    ParagraphFields.extendsReport (table xs (amounts h choice) (addr date))
      (u.encode (answer xs h choice date a j)) := by
  dsimp only
  have eq := RegistryArchive.projection old _ clean _ active.1
  let t := RegistryArchive.prepared (projection xs a) (dates date j)
  let b := updated h choice j.1 t.history
  have w := (VariantEnumeration.charges_iff ⟨b,t.cut,t.knownThrough,()⟩ (charge b (choice j.1))).mp
    (by cases choice j.1 <;> simp)
  refine ⟨w,?_⟩
  intro k v seen
  change (if j = k.1 then some (some (if k.2 then (charge b (choice j.1)).2 else
    (charge b (choice j.1)).1 - (h j.1).credited)) else none) = some v at seen
  split at seen
  · rename_i same
    have hist : t.history = DocumentArchive.batch xs (dates date j) :=
      congrArg Assessment.history eq
    dsimp only [b] at seen
    rw [hist,revised] at seen
    obtain ⟨p,which⟩ := k
    change j = p at same
    subst p
    cases which <;> exact Option.some.inj seen
  · contradiction

theorem linked (clean : RegistryArchive.Clean old (projection xs a)) (j : I × T) :
    accepts (RegistryArchive.dated (uses h choice) (dates date) j) (projection xs a)
      (table xs (amounts h choice) (addr date)) := by
  intro active
  exact ⟨_,chosen old xs h choice date a clean j active⟩

def combined := BalanceLinks.model old xs (records h) (amounts h choice) (uses h choice)
  (dates date) (addr date)

theorem admissible (clean : RegistryArchive.Clean old (projection xs a)) :
    (combined old xs h choice date).admissible a := by
  refine ⟨⟨clean.1,clean.2,?_⟩,clean,ready xs h choice date a⟩
  intro i t past
  exact ⟨DatedObservations.le_trans past clean.1,trivial⟩

/-- Даже если оба остатка равны нулю, в каждом ответе можно сохранить
одну заранее выбранную исходную сумму. -/
theorem faithful (clean : RegistryArchive.Clean old (projection xs a))
    (reached : ∀ j : I × T, a.cut.before (dates date j) = false) :
    ∃ o, Witness (combined old xs h choice date) a o ∧
      (∀ i t, a.cut.before t = false →
        SettlementReview.original (records h i) (cash xs i t) (amounts h choice i) (o.1 i t) =
          some (charge (h i) (choice i))) ∧
      ∀ j, o.2.2 j = some ((charge (h j.1) (choice j.1)).1,
        debt h choice j.1 - cash xs j.1 (dates date j)) := by
  have ok := admissible old xs h choice date a clean
  obtain ⟨left,l,kept⟩ := BalanceHistory.build old xs (records h) (amounts h choice) a ok.1
    (fun i => charge (h i) (choice i))
    (fun i => (VariantEnumeration.charges_iff ⟨h i,a.cut,a.knownThrough,()⟩
      (charge (h i) (choice i))).mp (by cases choice i <;> simp)) (fun _ => rfl)
  let right : LocalResult (uses h choice) (dates date) :=
    (table xs (amounts h choice) (addr date),fun j => some (answer xs h choice date a j))
  have r : Witness (RegistryArchive.model old (uses h choice) (dates date)) (projection xs a) right := by
    constructor
    · intro j
      have spec := chosen old xs h choice date a clean j ⟨reached j,trivial⟩
      exact ⟨fun _ => ⟨_,rfl,spec.1.1,spec.2⟩,fun no => False.elim (no ⟨reached j,trivial⟩)⟩
    · rintro _ _ _ ⟨j,n,c,f,rfl,rfl,on,rule,rfl⟩
      exact ⟨_,rfl,(chosen old xs h choice date a clean j on).1.2 n c f rule⟩
  have cover : Covered xs (uses h choice) (dates date) (addr date) a mask := by
    constructor
    · intro k
      exact ⟨k.1,⟨reached k.1,trivial⟩,by simp [mask]⟩
    · intro j _ k hit
      have e : j = k.1 := of_decide_eq_true hit
      subst j
      simp [dates,addr,Moment.before]
  refine ⟨(left,right),(Composition.witness_iff ..).mpr ⟨l,r,
    (coverage old xs _ _ _ a _ (foot h choice) right r).mpr cover,?_⟩,kept,?_⟩
  · intro k
    exact (congrFun (BalanceHistory.determined old xs _ _ a left l _ _
      (past _ _ _ _ _ _ cover k)) (addr date k).field).symm
  · intro j
    have hist := congrArg Assessment.history (RegistryArchive.projection old _ clean _ (reached j))
    change some (answer xs h choice date a j) = _
    unfold answer
    rw [hist,revised]
    unfold cash
    simp only [RegistryArchive.atDate,projection, Projection.apply]
    congr 2
    omega

theorem exact (valid : (combined old xs h choice date).admissible a) :
    (∃ o, Witness (combined old xs h choice date) a o) ↔
      ∀ j : I × T, a.cut.before (dates date j) = false := by
  constructor
  · intro w j
    have test := (criterion old xs _ _ _ _ _ a _ (foot h choice)).mp w
    exact past _ _ _ _ _ _ test.2.1 (j,false)
  · intro reached
    obtain ⟨o,w,_⟩ := faithful old xs h choice date a valid.2.1 reached
    exact ⟨o,w⟩

/-- Все моменты до горизонта, в том числе не содержащие платежей. -/
theorem everyMoment (clean : RegistryArchive.Clean old (projection xs a)) :
    ∃ o, Witness (combined old xs h choice
      (fun t : {t : Moment // a.cut.before t = false} => t.val)) a o :=
  (exact old xs h choice _ a (admissible old xs h choice _ a clean)).mpr fun j => j.2.property

instance active (j : I × T) :
    Decidable ((RegistryArchive.dated (uses h choice) (dates date) j).applies (projection xs a)) :=
  inferInstanceAs (Decidable (a.cut.before (dates date j) = false ∧ True))

def seed (j : I × T) :
    RegistrySearch.Evidence (RegistryArchive.dated (uses h choice) (dates date) j) (projection xs a) := by
  intro _ fixedHere
  have v : fixed ⟨.security,21⟩ = false := rfl
  exact False.elim (Bool.noConfusion (v.symm.trans fixedHere))

/-- Вне среза нет ответа. Внутри среза фиксируем исходное основание,
валовую сумму и связь с фактическим остатком в ведомости. -/
def consistentAt (left : Results xs (records h) (amounts h choice))
    (right : LocalResult (uses h choice) (dates (id : Moment → Moment))) :=
  ∀ i t, a.cut.before t = false →
    SettlementReview.original (records h i) (cash xs i t) (amounts h choice i) (left i t) =
      some (charge (h i) (choice i)) ∧
    ∃ balance : Nat, (left i t).1 .closing = some balance ∧
      right.2 (i,t) = some ((charge (h i) (choice i)).1,balance)

def timeline := Composition.model (BalanceHistory.model old xs (records h) (amounts h choice))
  (RegistryArchive.model old (uses h choice) (dates (id : Moment → Moment)))
  Projection.identity (projection xs) (consistentAt xs h choice)

theorem joint : JointlyRealizable (timeline old xs h choice) := by
  intro a valid
  have clean : RegistryArchive.Clean old (projection xs a) := valid.2.1
  let d := (id : Moment → Moment)
  obtain ⟨left,l,kept⟩ := BalanceHistory.build old xs (records h) (amounts h choice) a valid.1
    (fun i => charge (h i) (choice i))
    (fun i => (VariantEnumeration.charges_iff ⟨h i,a.cut,a.knownThrough,()⟩
      (charge (h i) (choice i))).mp (by cases choice i <;> simp)) (fun _ => rfl)
  let right : LocalResult (uses h choice) (dates d) :=
    (fun k => if a.cut.before k.1.2 = false then table xs (amounts h choice) (addr d) k else none,
     fun j => if a.cut.before j.2 = false then some (answer xs h choice d a j) else none)
  have r : Witness (RegistryArchive.model old (uses h choice) (dates d)) (projection xs a) right := by
    constructor
    · intro j
      constructor
      · intro on
        have past : a.cut.before j.2 = false := on.1
        have spec := chosen old xs h choice d a clean j on
        refine ⟨_,if_pos past,spec.1.1,?_⟩
        intro k v seen
        have hit : mask j k = true := by
          change (uses h choice j).encode (answer xs h choice d a j) k = some v at seen
          rw [← foot h choice j (answer xs h choice d a j) k,seen]
          rfl
        have eq : j = k.1 := of_decide_eq_true hit
        exact (if_pos (show a.cut.before k.1.2 = false from eq ▸ past)).trans (spec.2 k v seen)
      · intro off
        exact if_neg (fun p => off ⟨p,trivial⟩)
    · rintro _ _ _ ⟨j,n,c,f,rfl,rfl,on,rule,rfl⟩
      have past : a.cut.before j.2 = false := on.1
      exact ⟨_,if_pos past,(chosen old xs h choice d a clean j on).1.2 n c f rule⟩
  refine ⟨(left,right),(Composition.witness_iff ..).mpr ⟨l,r,?_⟩⟩
  intro i t past
  refine ⟨kept i t past,debt h choice i - min (cash xs i t) (debt h choice i),?_,(if_pos past).trans ?_⟩
  · rw [BalanceHistory.determined old xs _ _ a left l i t past]
    exact (rfl : schedule xs (amounts h choice) i t .closing =
      some (debt h choice i - min (cash xs i t) (debt h choice i)))
  · have hist := congrArg Assessment.history (RegistryArchive.projection old _ clean t past)
    change some (answer xs h choice d a (i,t)) = _
    unfold answer
    dsimp only [d,dates,id]
    rw [hist,revised]
    rfl

end Obligations.Audit.GuaranteeBalances
