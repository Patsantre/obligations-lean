import Audit.BookHellyIntervals
namespace Obligations.Audit.BookHelly
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity LocalVariants BookReadings
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
open BookBasis BookFill BookFill.ChargeTests BookChronology
open PersonalLiquidationConsistency (Sequence)
variable (part objected intact yes : Bool) (seq : Sequence)
variable {J : Type} (journal : J → Lawsuits String String)

variable (bounds : J → Bounds) (extra : J → Nat → Nat → Bool)

def rising := ∀ i x y u v, x ≤ u → y ≤ v → extra i x y = true → extra i u v = true

def test (j : J) (p : Pair) := inside (bounds j) p &&
  extra j (p.1.getD 0) (p.2.getD 0).toNat

def xCap (i : J) := min (bounds i).high 39
def yCap (i : J) := min (bounds i).most.toNat 30
def value (x y : Nat) : Pair := (some x,some y)

local notation "A" => accepts Mode.awaiting (test bounds extra)

theorem exact_value (i : J) (x y : Nat) :
    (A) i (value x y) ↔
      12 ≤ x ∧ (bounds i).low ≤ x ∧ x ≤ xCap bounds i ∧
      (bounds i).least ≤ (y : Int) ∧ 0 ≤ (bounds i).most ∧
      y ≤ yCap bounds i ∧ extra i x y = true := by
  simp only [accepts,test,Bool.and_eq_true,← and_assoc,box,allowed,between,value,
    Option.getD,Int.toNat_ofNat,xCap,yCap]
  simp
  by_cases h : 0 ≤ (bounds i).most
  · have eq := Int.toNat_of_nonneg h
    omega
  omega

def pick (f : J → Nat) : J → List J → J
  | a,[] => a
  | a,b::l => pick f (if f a ≤ f b then a else b) l

theorem minimum (f : J → Nat) (a : J) (l : List J) :
    pick f a l ∈ a::l ∧ ∀ i ∈ a::l, f (pick f a l) ≤ f i := by
  induction l generalizing a with
  | nil => simp [pick]
  | cons b l ih =>
    rw [pick]
    split
    · rename_i e
      obtain ⟨m,h⟩ := ih a
      refine ⟨?_,fun i hi => ?_⟩
      · simp at m ⊢;exact m.imp_right Or.inr
      rcases List.mem_cons.mp hi with rfl|hi
      · exact h _ (.head _)
      rcases List.mem_cons.mp hi with rfl|hi
      · exact Nat.le_trans (h _ (.head _)) e
      exact h _ (.tail _ hi)
    rename_i e
    obtain ⟨m,h⟩ := ih b
    refine ⟨.tail _ m,fun i hi => ?_⟩
    rcases List.mem_cons.mp hi with rfl|hi
    · exact Nat.le_trans (h _ (.head _)) (Nat.le_of_not_ge e)
    exact h _ hi

theorem top (up : rising extra) (i j k : J)
    (h : ∃ v, (A) i v ∧ (A) j v ∧ (A) k v)
    (x : xCap bounds i ≤ xCap bounds k) (y : yCap bounds j ≤ yCap bounds k) :
    (A) k (value (xCap bounds i) (yCap bounds j)) := by
  obtain ⟨⟨_|a,_|b⟩,hi,hj,hk⟩ := h <;> try (simp [accepts,test,inside] at hi;done)
  have nn : 0 ≤ b := by
    have g := ((box (bounds i) (some a,some b)).mp
      ⟨hi.1,(Bool.and_eq_true _ _).mp hi.2 |>.1⟩).2.2.2
    simp [between] at g
    omega
  have eq : (some a,some b) = value a b.toNat := by simp [value,Int.toNat_of_nonneg nn]
  rw [eq,exact_value] at hi hj hk
  rw [exact_value]
  obtain ⟨_,m,_,n,z,_,e⟩ := hk
  exact ⟨by omega,by omega,x,by omega,z,y,up k _ _ _ _ hi.2.2.1 hj.2.2.2.2.2.1 e⟩

theorem triples105 (up : rising extra) :
    simultaneous part objected intact yes seq .awaiting (test bounds extra) journal ↔
      ∀ i j k, ∃ v, explains part objected intact yes seq .awaiting (test bounds extra)
        journal [i,j,k] v := by
  constructor
  · rintro ⟨v,h,g⟩ i j k
    exact ⟨v,h,fun l _ => g l⟩
  intro all
  apply Classical.byContradiction
  intro bad
  obtain ⟨js,_,no⟩ := (BookBasis.obstruction ..).mp bad
  cases js with
  | nil => contradiction
  | cons a l =>
    let i := pick (xCap bounds) a l
    let j := pick (yCap bounds) a l
    obtain ⟨mi,xi⟩ := minimum (xCap bounds) a l
    obtain ⟨_,yj⟩ := minimum (yCap bounds) a l
    have h (k) (m : k ∈ a::l) :
        (A) k (value (xCap bounds i) (yCap bounds j)) := by
      apply top bounds extra up i j k _ (xi k m) (yj k m)
      obtain ⟨v,sc,t⟩ := all i j k
      have b := (space_exact part objected intact yes seq .awaiting v).mpr sc
      exact ⟨v,⟨b,(t i (by simp)).1⟩,⟨b,(t j (by simp)).1⟩,b,(t k (by simp)).1⟩
    have mem : value (xCap bounds i) (yCap bounds j) ∈
        BookBasis.candidates .awaiting (test bounds extra) (a::l) :=
      List.mem_filter.mpr ⟨(h i mi).1,List.all_eq_true.mpr fun k b => (h k b).2⟩
    rw [no] at mem
    cases mem

end Obligations.Audit.BookHelly
