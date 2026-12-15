import Audit.BookRefundOrderIntegration
namespace Obligations.Audit.BookCascade
open BookRefund BookImpute
open BookApportion (Amounts distinct uniqueNames)
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

abbrev Groups := List (List String)

def keys : Groups → List String
  | [] => []
  | g::gs => g ++ keys gs

def view (b : Amounts) (gs : Groups) := gs.map fun g => g.map b

def share (b : Amounts) : Groups → Nat → Amounts
  | [],_ => fun _ => 0
  | g::gs,p => fun i =>
    let d := total (g.map b)
    if i ∈ g then min p d * b i / d else share b gs (p-d) i

variable (b : Amounts) (gs : Groups) (p : Nat)

theorem rewrite_map {A B : Type} (xs : List A) (f g : A → B) (h : ∀ i ∈ xs, f i = g i) :
    xs.map f = xs.map g := by
  induction xs with
  | nil => rfl
  | cons i xs ih => rw [List.map,List.map,h i (.head _),ih (fun j m => h _ (.tail _ m))]

theorem outside (i : String) (m : i ∉ keys gs) : share b gs p i = 0 := by
  induction gs generalizing p with
  | nil => rfl
  | cons g gs ih =>
    rw [keys,ChoiceLossBook.mem_append] at m
    simp [share,show i ∉ g from fun x => m (.inl x),ih _ (fun x => m (.inr x))]

theorem same_view (x y : Amounts) (h : ∀ i ∈ keys gs, x i = y i) :
    view x gs = view y gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [keys] at h
    change g.map x :: view x gs = g.map y :: view y gs
    rw [rewrite_map g x y (fun i m => h i (List.mem_append_of_mem_left _ m)),
      ih (fun i m => h i (List.mem_append_of_mem_right _ m))]

theorem credit_view (ok : distinct (keys gs)) :
    view (share b gs p) gs = credit (view b gs) p := by
  induction gs generalizing p with
  | nil => rfl
  | cons g gs ih =>
    obtain ⟨_,tail,sep⟩ := (separated ..).mp ok
    change (g.map _) :: view _ gs = divide _ _ (g.map b) :: credit (view b gs) _
    congr 1
    · rw [divide,List.map_map]
      apply rewrite_map
      intro i m
      simp [share,m]
    rw [← ih _ tail]
    apply same_view
    intro i m
    have no : i ∉ g := fun hit => sep i hit m
    simp [share,no]

end Obligations.Audit.BookCascade
