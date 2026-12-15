import Audit.BookQuotaTiers
namespace Obligations.Audit.BookQuota
open BookCascade BookImpute
open BookRefund (numbers)
open BookApportion (Amounts distinct uniqueNames)
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def line (b : Amounts) (d u : Nat) : List String → Nat → Amounts
  | [],_ => fun _ => 0
  | i::g,c => fun j => if j = i then (c+u*b i)/d else line b d u g ((c+u*b i)%d) j

def give (high : Bool) (b : Amounts) : Groups → Nat → Amounts
  | [],_ => fun _ => 0
  | g::gs,p => fun i =>
    let d := total (g.map b)
    if i ∈ g then line b d (min p d) g (if high then d-1 else 0) i else give high b gs (p-d) i

variable (high : Bool) (b : Amounts)

theorem line_view (d u : Nat) (g : List String) (c : Nat) (ok : distinct g) :
    g.map (line b d u g c) = carry d u (g.map b) c := by
  induction g generalizing c with
  | nil => rfl
  | cons i g ih =>
    rw [List.map,List.map,carry,← ih _ ok.2]
    congr 1
    · simp [line]
    apply rewrite_map
    intro j m
    have ne : j ≠ i := by intro e; subst j; exact ok.1 m
    simp [line,ne]

theorem give_view (gs : Groups) (p : Nat) (ok : distinct (keys gs)) :
    view (give high b gs p) gs = choose high (view b gs) p := by
  induction gs generalizing p with
  | nil => rfl
  | cons g gs ih =>
    obtain ⟨a,t,sep⟩ := (BookRefund.separated ..).mp ok
    change (g.map _) :: view _ gs = pick high (g.map b) p :: choose high (view b gs) _
    congr 1
    · unfold pick
      dsimp only
      rw [← line_view _ _ _ _ _ a]
      apply rewrite_map
      intro i m
      simp [give,m]
    rw [← ih _ t]
    apply same_view
    intro i m
    have no : i ∉ g := fun hit => sep i hit m
    simp [give,no]

def allowed (b : Amounts) (s : Step) (x : Amounts) :=
  accepts (view b s.groups) s.wire.units (view x s.groups) ∧ ∀ i, i ∉ keys s.groups → x i = 0

def pay (high : Bool) (b : Amounts) (s : Step) := give high b s.groups s.wire.units

theorem realized (s : Step) (ok : distinct (keys s.groups)) :
    allowed b s (pay high b s) := by
  constructor
  · rw [pay,give_view _ _ _ _ ok]
    exact feasible ..
  suffices a : ∀ gs p i, i ∉ keys gs → give high b gs p i = 0 from a s.groups s.wire.units
  intro gs
  induction gs with
  | nil => intros; rfl
  | cons g gs ih =>
    intro p i m
    rw [keys,ChoiceLossBook.mem_append] at m
    simp [give,show i ∉ g from fun x => m (.inl x),ih _ _ (fun x => m (.inr x))]

end Obligations.Audit.BookQuota
