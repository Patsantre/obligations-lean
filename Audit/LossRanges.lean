import Audit.LossPayments
import Audit.LossBalanceTests

namespace Obligations.Audit.LossRanges
open Consistency Composition LossBalances LossPayments LossRegistry BalanceHistory
open IndependentGuarantee.BeneficiaryLiability GuaranteeLossConsistency SettlementPaths
open Surety (Moment)

structure Range where
  lower : Nat
  upper : Nat
  deriving DecidableEq, Repr

def bounds (h : Facts) (r : Payee) : Range :=
  match h.established with
  | some x => ⟨part r x,part r x⟩
  | none => ⟨h.loss - (h.pockets.total - part r h.pockets),min h.loss (part r h.pockets)⟩

variable (a : Assessment Facts Unit) (r : Payee)

theorem attainable (ok : GuaranteeLossConsistency.model.admissible a) (n : Nat) :
    (∃ x, GuaranteeLossConsistency.model.possible a x ∧ part r x = n) ↔
      (bounds a.history r).lower ≤ n ∧ n ≤ (bounds a.history r).upper := by
  cases e : a.history.established with
  | some x =>
    simp only [bounds,e]
    constructor
    · rintro ⟨y,h,rfl⟩
      rw [h.2 x e]
      exact ⟨Nat.le_refl _,Nat.le_refl _⟩
    · intro h
      exact ⟨x,⟨ok.2 x e,fun v eq => Option.some.inj (eq.symm.trans e)⟩,
        Nat.le_antisymm h.1 h.2⟩
  | none =>
    have cap : a.history.loss ≤ a.history.pockets.total := ok.1
    let p := a.history.pockets
    let m := a.history.loss
    constructor
    · rintro ⟨x,h,rfl⟩
      have g := h.1
      cases r <;> simp [bounds,e,part,portion,feasible,Shares.total] at g ⊢ <;> omega
    · intro h
      have gen (x : Shares) (f : feasible a.history.pockets a.history.loss x) :
          GuaranteeLossConsistency.model.possible a x :=
        ⟨f,fun v hv => by rw [e] at hv; contradiction⟩
      cases r
      · refine ⟨⟨n,min (m-n) p.principal,m-n-p.principal⟩,gen _ ?_,rfl⟩
        simp [bounds,e,part,portion,p,m,feasible,Shares.total] at h cap ⊢
        omega
      · refine ⟨⟨min (m-n) p.bank,n,m-n-p.bank⟩,gen _ ?_,rfl⟩
        simp [bounds,e,part,portion,p,m,feasible,Shares.total] at h cap ⊢
        omega
      · refine ⟨⟨min (m-n) p.bank,m-n-p.bank,n⟩,gen _ ?_,rfl⟩
        simp [bounds,e,part,portion,p,m,feasible,Shares.total] at h cap ⊢
        omega

def amounts (d : Range) (p : Nat) : Field → Range
  | .opening => d
  | .credited => ⟨min p d.lower,min p d.upper⟩
  | .closing => ⟨d.lower - p,d.upper - p⟩
  | .excess => ⟨p - d.upper,p - d.lower⟩

theorem image (d : Range) (le : d.lower ≤ d.upper) (p : Nat) (f : Field) (n : Nat) :
    (∃ m, (d.lower ≤ m ∧ m ≤ d.upper) ∧ result m p f = some n) ↔
      (amounts d p f).lower ≤ n ∧ n ≤ (amounts d p f).upper := by
  constructor
  · rintro ⟨m,h,w⟩
    cases f <;> simp [amounts,result] at w ⊢ <;> omega
  · intro h
    cases f with
    | opening => exact ⟨n,h,rfl⟩
    | credited => exact ⟨max d.lower n,by simp [amounts,result] at h ⊢; omega⟩
    | closing => exact ⟨min d.upper (n+p),by simp [amounts,result] at h ⊢; omega⟩
    | excess => exact ⟨max d.lower (p-n),by simp [amounts,result] at h ⊢; omega⟩

theorem ordered (ok : GuaranteeLossConsistency.model.admissible a) :
    (bounds a.history r).lower ≤ (bounds a.history r).upper := by
  obtain ⟨x,h⟩ := loss_realizable a ok
  have b := (attainable a r ok _).mp ⟨x,h.1,rfl⟩
  exact Nat.le_trans b.1 b.2

variable (old : List SettlementSeries.Receipt) (xs : File Payee) (t : Moment) (f : Field)

def rangeAt := amounts (bounds a.history r) (cash xs r t) f

theorem read (out) (w : Witness (LossPayments.linked old xs) a out) (past : a.cut.before t = false) :
    out.1.2 r t f = result (part r out.1.1) (cash xs r t) f := by
  have row : out.1.2 = SharedBalances.rows xs portion out.1.1 a := w.1.1.2.1
  rw [row]
  cases r <;> simp only [SharedBalances.rows,if_pos past,schedule,portion,part,
    SettlementSeries.ledger,Option.getD]

theorem exact (ok : (LossPayments.linked old xs).admissible a) (past : a.cut.before t = false) (n : Nat) :
    (∃ out, Witness (LossPayments.linked old xs) a out ∧ out.1.2 r t f = some n) ↔
      (rangeAt a r xs t f).lower ≤ n ∧ n ≤ (rangeAt a r xs t f).upper := by
  rw [rangeAt,← image _ (ordered a r ok.1.1)]
  constructor
  · rintro ⟨out,w,h⟩
    rw [read a r old xs t f out w past] at h
    exact ⟨_,(attainable a r ok.1.1 _).mp ⟨_,w.1.1.1,rfl⟩,h⟩
  · rintro ⟨m,within,h⟩
    obtain ⟨x,v,eq⟩ := (attainable a r ok.1.1 m).mpr within
    obtain ⟨ys,l⟩ := (LossBalances.exact old xs a ok.1 x).mpr v
    obtain ⟨right,w⟩ := preserve old xs a ok.1 x ys l
    refine ⟨_,w,(read a r old xs t f _ w past).trans ?_⟩
    exact eq.symm ▸ h

inductive Answer where
  | future
  | determined (n : Nat)
  | unresolved (lo hi : Nat)
  deriving DecidableEq, Repr

def inspect :=
  if a.cut.before t then Answer.future else
  let d := rangeAt a r xs t f
  if d.lower = d.upper then .determined d.lower else .unresolved d.lower d.upper

theorem determined (ok : (LossPayments.linked old xs).admissible a) (n : Nat) :
    inspect a r xs t f = .determined n ↔
      ∀ out, Witness (LossPayments.linked old xs) a out → out.1.2 r t f = some n := by
  cases past : a.cut.before t with
  | true =>
    obtain ⟨out,w⟩ := LossPayments.joint old xs a ok
    have row : out.1.2 = SharedBalances.rows xs portion out.1.1 a := w.1.1.2.1
    constructor
    · simp [inspect,past]
    · intro all
      have impossible := all out w
      simp [row,SharedBalances.rows,past,SettlementReview.openLedger] at impossible
  | false =>
    let d := rangeAt a r xs t f
    have feasible (out) (w : Witness (LossPayments.linked old xs) a out) :
        ∃ v, out.1.2 r t f = some v ∧ d.lower ≤ v ∧ v ≤ d.upper := by
      have eq := read a r old xs t f out w past
      have value : ∃ v, out.1.2 r t f = some v := by
        rw [eq]
        cases f <;> exact ⟨_,rfl⟩
      obtain ⟨v,h⟩ := value
      exact ⟨v,h,(exact a r old xs t f ok past v).mp ⟨_,w,h⟩⟩
    constructor
    · intro h out w
      obtain ⟨v,eq,l,u⟩ := feasible out w
      change (if a.cut.before t then Answer.future else
        if d.lower = d.upper then .determined d.lower else .unresolved d.lower d.upper) = _ at h
      rw [past,if_neg (by decide : ¬ false = true)] at h
      split at h
      · cases h
        rw [eq,show v = d.lower by omega]
      · contradiction
    · intro all
      obtain ⟨o,w⟩ := LossPayments.joint old xs a ok
      obtain ⟨v,_,l,u⟩ := feasible o w
      have must (k : Nat) (h : d.lower ≤ k ∧ k ≤ d.upper) : k = n := by
        obtain ⟨y,z,eq⟩ := (exact a r old xs t f ok past k).mpr h
        exact Option.some.inj (eq.symm.trans (all y z))
      have left := must d.lower (by omega)
      have right := must d.upper (by omega)
      simp [inspect,past,← show d = rangeAt a r xs t f from rfl,left,right]

/-- Набор записей, включая разные даты, требует одной и той же тройки. -/
theorem simultaneous (ok : (LossPayments.linked old xs).admissible a)
    (report : Key → Option Nat)
    (timely : ∀ k v, report k = some v → a.cut.before k.2.1 = false) :
    (∃ o, Witness (LossPayments.linked old xs) a o ∧
      ∀ k v, report k = some v → o.1.2 k.1 k.2.1 k.2.2 = some v) ↔
    ∃ x, GuaranteeLossConsistency.model.possible a x ∧
      ∀ k v, report k = some v →
        result (part k.1 x) (cash xs k.1 k.2.1) k.2.2 = some v := by
  constructor
  · rintro ⟨o,w,h⟩
    refine ⟨o.1.1,w.1.1.1,?_⟩
    intro k v hit
    exact (read a _ old xs _ _ o w (timely k v hit)).symm.trans (h k v hit)
  · rintro ⟨x,g,h⟩
    obtain ⟨ys,l⟩ := (LossBalances.exact old xs a ok.1 x).mpr g
    obtain ⟨right,w⟩ := preserve old xs a ok.1 x ys l
    exact ⟨_,w,fun k v hit => (read a _ old xs _ _ _ w (timely k v hit)).trans (h k v hit)⟩

open LossBalanceTests (book caseAt)

theorem partialFacts :
    inspect (caseAt none) .bank book ⟨8,0⟩ .opening = .unresolved 0 4 ∧
    inspect (caseAt none) .bank book ⟨8,0⟩ .closing = .determined 0 ∧
    inspect (caseAt none) .bank book ⟨8,0⟩ .credited = .unresolved 0 4 ∧
    inspect (caseAt none) .bank book ⟨8,0⟩ .excess = .unresolved 1 5 ∧
    inspect (caseAt none) .surety book ⟨8,0⟩ .excess = .determined 0 ∧
    inspect (caseAt none) .surety book ⟨9,0⟩ .closing = .future := by decide

theorem correlation :
    let m := LossPayments.linked [] book
    let b := caseAt none
    let p : Moment := ⟨8,0⟩
    (∃ o, Witness m b o ∧ o.1.2 .bank p .credited = some 4) ∧
    (∃ o, Witness m b o ∧ o.1.2 .bank p .excess = some 5) ∧
    ¬ ∃ o, Witness m b o ∧ o.1.2 .bank p .credited = some 4 ∧ o.1.2 .bank p .excess = some 5 := by
  have ok := (sameDomain [] book _).mpr LossBalanceTests.ok
  refine ⟨(exact _ .bank [] book ⟨8,0⟩ .credited ok rfl 4).mpr (by decide),
    (exact _ .bank [] book ⟨8,0⟩ .excess ok rfl 5).mpr (by decide),?_⟩
  rintro ⟨o,w,h,g⟩
  have u := read _ .bank [] book ⟨8,0⟩ .credited o w rfl
  have v := read _ .bank [] book ⟨8,0⟩ .excess o w rfl
  have one : min 5 (part .bank o.1.1) = 4 := Option.some.inj (u.symm.trans h)
  have two : 5 - min 5 (part .bank o.1.1) = 5 := Option.some.inj (v.symm.trans g)
  omega

end Obligations.Audit.LossRanges
