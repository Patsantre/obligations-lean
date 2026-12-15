import Audit.BookIdentityCases
namespace Obligations.Audit.BookFill
open Consistency Composition BookReadings BookChronology BookSuretyPayment
open Surety (ConsecutivePayments PostedPayments Moment)
namespace Identity
variable {Id Party I : Type} [DecidableEq Id] [DecidableEq Party] {r : Profile}
variable (d e : Case Id Party r)
variable (cases : I → Case Id Party r)
local notation "P" => fun i => planOf (cases i)

theorem limits (xs : Lawsuits Id Party) (k : Key) :
    (planOf d).low xs k ≤ (planOf d).high xs k := by
  have b := ((range d.cut d.day d.amount _ _).mp
    (endpoints d.cut d.day d.amount _ (summary_ok d.out d.cut d.day xs).2).1).2
  cases k <;> first | exact Nat.le_refl _ | exact b

theorem payment_fields (xs ys : Lawsuits Id Party) (eq : d.p = e.p) (k : Key)
    (one : k ≠ .surviving) (two : k ≠ .untouched) :
    (planOf d).low xs k = (planOf e).low ys k := by
  have before := d.before
  have after := d.after
  rw [eq,e.before] at before
  rw [eq,e.after] at after
  change atBalance d.p d.a d.b d.other _ k = atBalance e.p e.a e.b e.other _ k
  rw [eq,← Except.ok.inj before,← Except.ok.inj after]
  cases k <;> first | rfl | contradiction

theorem snapshot_field (xs : Lawsuits Id Party) (key : sameSnapshot d e)
    (file : d.out.file = e.out.file) (dem : d.p.demand = e.p.demand)
    (imp : d.p.imputation = e.p.imputation) :
    (planOf d).low xs .surviving = (planOf e).low xs .surviving := by
  have now := d.now
  rw [file,key.2.2,dem,imp,e.now] at now
  change lo d.amount (summaryOf d.out d.cut d.day xs) = lo e.amount (summaryOf e.out e.cut e.day xs)
  unfold summaryOf
  rw [file,key.2.1,key.2.2,Except.ok.inj now]

theorem shared_lower (h : I → Lawsuits Id Party) (ok : consistentFacts cases h)
    (x z : Portfolio.Address I) (edge : links cases x z) :
    Portfolio.lower P h x = Portfolio.lower P h z := by
  obtain ⟨i,k⟩ := x
  obtain ⟨j,l⟩ := z
  have eq : k = l := edge.1
  subst l
  have same := edge.2
  change (planOf (cases i)).low (h i) k = (planOf (cases j)).low (h j) k
  cases k
  all_goals first
    | exact payment_fields _ _ _ _ (ok.1 i j same) _ (by intro bad; cases bad) (by intro bad; cases bad)
    | exact congrArg (fun t => (planOf (cases t)).low (h t) .untouched) same
    | skip
  obtain ⟨file,dem,imp,eq⟩ := ok.2 i j same
  rw [eq]
  exact snapshot_field _ _ _ same file dem imp

theorem shared_joint :
    JointlyRealizable (Portfolio.combined P (links cases) (consistentFacts cases)) := by
  apply Portfolio.by_selection _ _ _ (Portfolio.lower P)
  · exact fun _ _ _ => ⟨Nat.le_refl _,limits _ _ _⟩
  exact shared_lower cases

end Identity
end Obligations.Audit.BookFill
