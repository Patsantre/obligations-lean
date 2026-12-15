import Audit.BookFXRegisterRule
namespace Obligations.Audit.BookFXRegister
open CurrencyClause CurrencyPayment CurrencyConsistency
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

structure Days where
  first : Nat
  last : Nat
  order : first ≤ last
  deriving DecidableEq

def run : Nat → Nat → List Nat
  | _,0 => []
  | a,n+1 => a :: run (a+1) n

theorem runs (a n d : Nat) : d ∈ run a n ↔ a ≤ d ∧ d < a+n := by
  induction n generalizing a with
  | zero => simp [run]
  | succ n ih => rw [run,List.mem_cons,ih]; omega

def dates (w : Days) := run w.first (w.last+1-w.first)
def inside (w : Days) (d : Nat) := w.first ≤ d ∧ d ≤ w.last

theorem datesExact (w : Days) (d : Nat) : d ∈ dates w ↔ inside w d := by
  rw [dates,runs,inside]
  have := w.order
  omega

variable (r : Reading) (t : Terms) (w : Days)
def constantQuote : Option Quote :=
  let q := quote r t w.first
  if (dates w).all (fun d => decide (quote r t d = q)) then some q else none

theorem constantExact (q : Quote) :
    constantQuote r t w = some q ↔ ∀ d, inside w d → answer r t d = claim q := by
  simp only [constantQuote,quoteExact]
  constructor
  · split
    next h =>
      intro eq d mem
      simp only [List.all_eq_true,decide_eq_true_eq,datesExact] at h
      exact (Option.some.inj eq).symm.trans (h d mem).symm
    simp
  intro h
  have start := h w.first ⟨Nat.le_refl _,w.order⟩
  rw [if_pos _,start]
  simp only [List.all_eq_true,decide_eq_true_eq,datesExact]
  exact fun d mem => (h d mem).symm.trans start

theorem variation :
    constantQuote r t w = none ↔
      ∃ i j, inside w i ∧ inside w j ∧ answer r t i ≠ answer r t j := by
  constructor
  · intro no
    apply Classical.byContradiction
    intro h
    have k := (constantExact r t w (quote r t w.first)).mpr (by
      intro d mem
      rw [← answerExact]
      exact Classical.byContradiction fun ne => h ⟨d,w.first,mem,⟨Nat.le_refl _,w.order⟩,ne⟩)
    cases no.symm.trans k
  rintro ⟨i,j,a,b,k⟩
  cases e : constantQuote r t w with
  | none => rfl
  | some q =>
    have h := (constantExact ..).mp e
    exact False.elim (k ((h i a).trans (h j b).symm))

structure Curve where
  days : Days
  values : List Quote
  common : Option Quote
  deriving DecidableEq

def curve : Curve := ⟨w,(dates w).map (quote r t),constantQuote r t w⟩

def rows : List Nat → List Quote → Prop
  | [],[] => True
  | d::ds,q::qs => answer r t d = claim q ∧ rows ds qs
  | _,_ => False

def describes (c : Curve) :=
  c.days = w ∧ rows r t (dates w) c.values ∧
  ∀ q, c.common = some q ↔ ∀ d, inside w d → answer r t d = claim q

theorem rowsExact (ds : List Nat) (qs : List Quote) :
    rows r t ds qs ↔ qs = ds.map (quote r t) := by
  induction ds generalizing qs with
  | nil => cases qs <;> simp [rows]
  | cons d ds ih =>
    cases qs <;> simp [rows,quoteExact,ih]

theorem describesExact (c : Curve) : describes r t w c ↔ c = curve r t w := by
  simp only [describes,rowsExact,← constantExact]
  constructor
  · rintro ⟨a,b,h⟩
    have eq : c.common = constantQuote r t w := by
      cases e : c.common with
      | some q => exact ((h q).mp e).symm
      | none =>
        cases k : constantQuote r t w with
        | none => rfl
        | some q => cases e.symm.trans ((h q).mpr k)
    cases c
    simp_all [curve]
  rintro rfl
  exact ⟨rfl,rfl,fun _ => Iff.rfl⟩

end Obligations.Audit.BookFXRegister
