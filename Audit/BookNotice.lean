import Audit.BookCarryCases
import Audit.BookCarryTests
namespace Obligations.Audit.BookFill.Sales.Timed
open Consistency Composition BookReadings BookChronology Identity Events Surety
variable {Id P I : Type} [DecidableEq Id] [DecidableEq P]
variable (p : ConsecutivePayments Id P) (rows : List (Notice Id))
  (cut : Moment) (day limit : Nat) (m : Resale Id P) (o : Order) (s : Summary Id P)

def initial := portionAt (Summary.pool p s) s.lots m o
def groupedAt := receive s.base s.first.sold.day (initial p m o s)
def rowAt : Events.Sale Id := ⟨debtOf p,p.suretyPayment.day,s.first.sold,day,initial p m o s⟩

def compute : Option (Summary Id P × Nat) := do
  let data ← calculate p rows cut day limit
  let n ← ((groupedAt p m o data).file.collectiblePrincipal day p.demand none p.imputation).toOption
  return (data,n)

variable (n : Nat)

theorem compute_exact : compute p rows cut day limit m o = some (s,n) ↔
    calculate p rows cut day limit = some s ∧
    (groupedAt p m o s).file.collectiblePrincipal day p.demand none p.imputation = .ok n := by
  unfold compute
  cases calculate p rows cut day limit with
  | none => simp
  | some data =>
    cases a : (groupedAt p m o data).file.collectiblePrincipal day p.demand none p.imputation with
    | error err =>
      simp only [bind,Option.bind,a,Except.toOption,Option.some.injEq]
      constructor
      · intro bad; contradiction
      rintro ⟨rfl,bad⟩
      rw [a] at bad
      contradiction
    | ok value =>
      simp only [bind,Option.bind,a,Except.toOption,Option.some.injEq,Prod.mk.injEq]
      change (some (data,value) = some (s,n)) ↔ _
      simp only [Option.some.injEq,Prod.mk.injEq]
      constructor <;> rintro ⟨rfl,e⟩ <;> simp [a] at e ⊢ <;> exact e

theorem initial_realized (q : BookSanctions.Case Id P) (terms : Terms) (profile : q.reading = sarbash)
    (ok : compute p rows cut day q.interest.cut.day m o = some (s,n)) :
    Realized p q terms s.base cut day n (Summary.pool p s)
      (total (s.lots.filter (includeAt m.effective o))) s.first.sold.day (initial p m o s) := by
  obtain ⟨run,due⟩ := (compute_exact ..).mp ok
  have full := realized p rows cut day s q terms profile run
  obtain ⟨a,b,c,d,e,f,_,_⟩ := full
  refine ⟨a,b,c,d,e,f,?_,due⟩
  rw [profile]
  exact (conserved _ _ _).1

theorem journal_entry (j : Journal Id P)
    (run : calculate p rows cut day limit = some s)
    (pay : payment j (debtOf p) p.suretyPayment.day = some p)
    (row : Events.saleAt j (debtOf p) cut day = some (rowAt p day m o s)) :
    reconstruct j (debtOf p) cut day = some (p,groupedAt p m o s) := by
  unfold reconstruct
  rw [row]
  simp only [rowAt,bind,Option.bind,pay,((calculate_exact ..).mp run).post,Except.toOption]
  rfl

end Obligations.Audit.BookFill.Sales.Timed
