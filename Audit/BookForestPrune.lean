import Audit.BookForestSingle
namespace Obligations.Audit.BookForest
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity LocalVariants BookReadings
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
variable {Q K : Type} {V : K → Type}
variable (f : Forest Q) (P : Q → (∀ k, V k) → Prop) (uses : Q → K → Prop)
local notation "O" => Outcome K V

def keep : Nat → Q → (O) → Prop
  | 0,i,x => P i x
  | n+1,i,x => P i x ∧ ∀ j, f.parent j = i → j ≠ i →
    ∃ y, keep n j y ∧ agrees (V := V) uses i j x y

local notation "Live" => keep f P uses
theorem original (n : Nat) (i : Q) (x : O) (h : Live n i x) : P i x := by
  cases n with
  | zero => exact h
  | succ n => exact h.1

theorem survives (x : O) (ok : ∀ i, P i x) (n : Nat) (i : Q) : Live n i x := by
  induction n generalizing i with
  | zero => exact ok i
  | succ n ih => exact ⟨ok i,fun j _ _ => ⟨x,ih j,fun _ _ _ => rfl⟩⟩

theorem earlier (i : Q) (x : O) (n m : Nat) (le : m ≤ n)
    (ok : Live n i x) : Live m i x := by
  induction m generalizing n i x with
  | zero => exact original f P uses n i x ok
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      refine ⟨ok.1,?_⟩
      intro j he ne
      obtain ⟨y,h,a⟩ := ok.2 j he ne
      exact ⟨y,ih j y n (by omega) h,a⟩

theorem localKeep (loc : localRule P uses) (n : Nat) :
    localRule (Live n) uses := by
  intro i x y ok eq
  cases n with
  | zero => exact loc i x y ok eq
  | succ n =>
    refine ⟨loc i x y ok.1 eq,?_⟩
    intro j he ne
    obtain ⟨z,h,a⟩ := ok.2 j he ne
    exact ⟨z,h,fun k u v => (eq k u).symm.trans (a k u v)⟩

variable (d : Nat)
def rest (i : Q) := Live (d - f.level i) i

theorem remain (bound : ∀ i, f.level i ≤ d) :
    supports f (rest f P uses d) uses := by
  intro i ne x h
  have lt := f.down i ne
  have hi := bound i
  have step := earlier f P uses (f.parent i) x _ (d - f.level i + 1) (by omega : d - f.level i + 1 ≤ d - f.level (f.parent i)) h
  exact step.2 i rfl (Ne.symm ne)

end Obligations.Audit.BookForest
