import Audit.BookYieldRegisterRows
namespace Obligations.Audit.BookYieldRegister
open InterestForUse UseInterestConsistency PaymentComponents Consistency Composition
open CurrencyClause (Nominal Rounding Medium)
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
open BookFXRegister (Quote Report)

def lookup (d : Nat) : List Nat → List Quote → Option Quote
  | i::tail,q::qs => if i = d then some q else lookup d tail qs
  | _,_ => none

theorem lookupExact (d : Nat) (ns : List Nat) (f : Nat → Quote) :
    lookup d ns (ns.map f) = if d ∈ ns then some (f d) else none := by
  induction ns with
  | nil => simp [lookup]
  | cons i ns ih =>
    by_cases e : i = d
    · simp [lookup,e]
    simp [lookup,ih,e,Ne.symm e]

def readPrice (d : Nat) : Report → Option Quote
  | .dated k q => if k = d then some q else none
  | .openDate c => lookup d (BookFXRegister.dates c.days) c.values
  | _ => none

theorem linked (x : Case) (newer : Bool) (d : Nat) :
    readPrice d (BookFXRegister.line x.1.2 (profile newer)) = price x newer d := by
  unfold BookFXRegister.line price days
  cases BookFXRegister.route x.1.2 (profile newer) with
  | none => simp [readPrice]
  | some k =>
    cases k with
    | none => exact lookupExact ..
    | some t =>
      cases t with
      | none => simp [readPrice]
      | some i =>
        by_cases e : i = d
        · simp [readPrice,e]
        simp [readPrice,e,Ne.symm e]

def agrees (x y : Case) :=
  [false,true].all fun a => [false,true].all fun b =>
    (days x a ++ days y a).all fun d => decide (result x a b d = result y a b d)

theorem agreesExact (x y : Case) :
    agrees x y = true ↔ result x = result y := by
  simp only [agrees,List.all_eq_true,decide_eq_true_eq,BookReceiveRegister.inBoth]
  constructor
  · intro h
    funext a b d
    by_cases e : d ∈ days x a ∨ d ∈ days y a
    · exact h a (by cases a <;> simp) b (by cases b <;> simp) d e
    simp only [not_or] at e
    simp [result,price,e.1,e.2,evaluate]
  intro e a _ b _ d _
  rw [e]

abbrev Summary := Bool × Entries
def summary (x : Case) : Summary := (reference x.2,result x)

def supports (x : Case) (s : BookFXRegister.Entry) (o : Summary) :=
  (o.1 = true ↔ matchesExample x.2) ∧ writes x o.2 ∧
    ∀ newer later d, o.2 newer later d =
      evaluate x.2 later d (readPrice d (if newer then s.2 else s.1))

theorem supportsExact (x : Case) (o : Summary) :
    supports x (BookFXRegister.result x.1.2) o ↔ o = summary x := by
  simp only [supports,← referenceExact,writesExact]
  constructor
  · exact fun h => Prod.ext (Bool.eq_iff_iff.mpr h.1) h.2.1
  rintro rfl
  refine ⟨Iff.rfl,rfl,?_⟩
  intro newer later d
  have e : (if newer then (BookFXRegister.result x.1.2).2 else (BookFXRegister.result x.1.2).1) =
      BookFXRegister.line x.1.2 (profile newer) := by cases newer <;> rfl
  rw [e,linked]
  rfl

def agree (x y : Case) := decide (reference x.2 = reference y.2) && agrees x y
theorem agreeExact (x y : Case) : agree x y = true ↔ summary x = summary y := by
  simp only [agree,summary,Prod.mk.injEq,Bool.and_eq_true,decide_eq_true_eq,agreesExact]

end Obligations.Audit.BookYieldRegister
