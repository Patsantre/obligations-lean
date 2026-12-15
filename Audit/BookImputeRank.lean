import Audit.BookImputeTiers
namespace Obligations.Audit.BookImpute
open PaymentAllocation Consistency Composition

structure Key where
  secured : Bool
  date : Nat
  deriving DecidableEq

def precedes (a b : Key) : Bool :=
  if a.secured == b.secured then decide (a.date < b.date) else !a.secured

theorem reverse (a b : Key) (h : precedes a b = false) (ne : a ≠ b) :
    precedes b a = true := by
  obtain ⟨_|_,i⟩ := a <;> obtain ⟨_|_,j⟩ := b <;>
    simp_all [precedes] <;> omega

structure Item where
  id : Nat
  amount : Nat
  deriving DecidableEq

abbrev Group := Key × List Item
abbrev Input := List (Key × Item)

def insert (k : Key) (x : Item) : List Group → List Group
  | [] => [(k,[x])]
  | (a,xs)::gs =>
    if precedes k a then (k,[x])::(a,xs)::gs
    else if k = a then (a,x::xs)::gs else (a,xs)::insert k x gs

def sort : Input → List Group
  | [] => []
  | (k,x)::xs => insert k x (sort xs)

def above (bound : Option Key) (k : Key) : Prop :=
  match bound with
  | none => True
  | some a => precedes a k = true

def sorted : Option Key → List Group → Prop
  | _, [] => True
  | bound, (a,xs)::gs => above bound a ∧ xs ≠ [] ∧ sorted (some a) gs

theorem place (k : Key) (x : Item) (gs : List Group) (bound : Option Key)
    (ok : sorted bound gs) (prior : above bound k) : sorted bound (insert k x gs) := by
  induction gs generalizing bound with
  | nil => exact ⟨prior,by simp,trivial⟩
  | cons g gs ih =>
    obtain ⟨a,xs⟩ := g
    obtain ⟨lead,ne,tail⟩ := ok
    rw [insert]
    split
    · rename_i h
      exact ⟨prior,by simp,h,ne,tail⟩
    rename_i h
    split
    · exact ⟨lead,by simp,tail⟩
    rename_i diff
    exact ⟨lead,ne,ih _ tail (reverse _ _ (by simpa using h) diff)⟩

theorem ordered (xs : Input) : sorted none (sort xs) := by
  induction xs with
  | nil => trivial
  | cons a xs ih => exact place _ _ _ _ ih trivial

variable (f : Key → Item → Nat)

def weight : Input → Nat
  | [] => 0
  | (k,x)::xs => f k x + weight xs

def grouped : List Group → Nat
  | [] => 0
  | (k,xs)::gs => total (xs.map (f k)) + grouped gs

theorem added (k : Key) (x : Item) (gs : List Group) :
    grouped f (insert k x gs) = f k x + grouped f gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    obtain ⟨a,xs⟩ := g
    rw [insert]
    split
    · simp [grouped,total]
    split
    · subst k; simp [grouped,total,Nat.add_assoc]
    simp only [grouped,ih]; omega

theorem counted (xs : Input) : grouped f (sort xs) = weight f xs := by
  induction xs with
  | nil => rfl
  | cons g xs ih =>
    obtain ⟨k,x⟩ := g
    rw [sort,added,ih,weight]

def amounts (xs : Input) : Tiers := (sort xs).map fun g => g.2.map Item.amount

theorem counted_money (xs : Input) : sum (amounts xs) = weight (fun _ x => x.amount) xs := by
  rw [← counted]
  unfold amounts
  induction sort xs with
  | nil => rfl
  | cons g gs ih => exact congrArg (total (g.2.map Item.amount) + ·) ih

end Obligations.Audit.BookImpute
