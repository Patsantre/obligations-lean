import Audit.BookReceiveRegisterGap
namespace Obligations.Audit.BookReceiveRegister
open ProperRecipient RecipientPayment RecipientConsistency BookReceipt
open Consistency Composition BookFill.ChargeTests
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def amount (xs : List AmountOnDay) (d : Nat) := xs.foldr
  (fun x n => if x.day = d then x.amount + n else n) 0

theorem zero (xs : List AmountOnDay) : seen 0 xs = amount xs 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x.day = 0 <;> simp [seen,amount,List.foldr,h,ih]

theorem increment (xs : List AmountOnDay) (d : Nat) :
    seen (d+1) xs = seen d xs + amount xs (d+1) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [seen,amount,List.foldr] at *
    split <;> split <;> split <;> omega

theorem dayExact (xs ys : List AmountOnDay) :
    (∀ d, seen d xs = seen d ys) ↔ amount xs = amount ys := by
  constructor
  · intro all
    funext d
    cases d with
    | zero => rw [← zero,← zero,all]
    | succ d =>
      have e := all (d+1)
      rw [increment,increment,all d] at e
      exact Nat.add_left_cancel e
  intro same d
  induction d with
  | zero => rw [zero,zero,same]
  | succ d ih => rw [increment,increment,same,ih]

def disputed (v : Version) :=
  v.route.authority = .formerPower false .neitherKnewNorShouldHaveKnown

theorem amounts (v : Version) (ok : fits v = true) (d : Nat) :
    (entry v d).shown = seen d v.route.receipts ∧
    (entry v d).liberal = (if v.route.authority = .formerPower false .neitherKnewNorShouldHaveKnown
      then if 2 ≤ d then 1500 else 0 else seen d v.route.receipts) := by
  obtain ⟨cash,off,_⟩ := (fitsExact v).mp ok
  have other : (tender v).recipient ≠ (BookRevaluation.frame BookWireTests.sales counter.before).seller := by
    change "получатель" ≠ "К"
    decide
  cases e : v.route.authority with
  | formerPower b k =>
    cases b <;> cases k <;> simp [entry,credit,broad,protectedByText,other,e,cash,Authority.bindsCreditor] at off ⊢
  | _ => simp [entry,credit,broad,protectedByText,other,e,cash,Authority.bindsCreditor] at off ⊢

def controls (v : Version) (d : Nat) := ((entry v d).notarial,(entry v d).waited)

theorem identify (v w : Version) (a : fits v = true) (b : fits w = true) :
    entry v = entry w ↔
    amount v.route.receipts = amount w.route.receipts ∧
    (disputed v ↔ disputed w) ∧ controls v = controls w := by
  constructor
  · intro h
    refine ⟨(dayExact ..).mp ?_,?_,by unfold controls; rw [h]⟩
    · intro d
      rw [← (amounts v a d).1,← (amounts w b d).1,h]
    have t : ¬ disputed v ↔ ¬ disputed w := by
      exact (noGap v a).symm.trans ((show (∀ d, (entry v d).common ≠ none) ↔ (∀ d, (entry w d).common ≠ none) by rw [h]).trans (noGap w b))
    unfold disputed at *
    simpa using not_congr t
  rintro ⟨money,same,ctrl⟩
  funext d
  have p := congrFun ctrl d
  have l := (explainsExact v d _).mpr rfl
  have r := (explainsExact w d _).mpr rfl
  have sh : (entry v d).shown = (entry w d).shown := by
    rw [(amounts v a d).1,(amounts w b d).1,(dayExact ..).mpr money d]
  have lib : (entry v d).liberal = (entry w d).liberal := by
    unfold disputed at same
    simp only [(amounts v a d).2,(amounts w b d).2,same,(dayExact ..).mpr money d]
  have common : (entry v d).common = (entry w d).common := by
    rw [l.2.2.1,r.2.2.1,sh,lib]
  exact (show ∀ x y : Entry, (x.notarial,x.waited) = (y.notarial,y.waited) →
    x.shown = y.shown → x.liberal = y.liberal → x.common = y.common → x = y by
      rintro ⟨_,_,_,_,_⟩ ⟨_,_,_,_,_⟩ h u i j
      obtain ⟨e,f⟩ := Prod.mk.inj h
      simp_all only [Entry.mk.injEq,and_self]) _ _ p sh lib common

end Obligations.Audit.BookReceiveRegister
