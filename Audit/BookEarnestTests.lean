import Audit.BookEarnestTable
namespace Obligations.Audit.BookEarnest
open EarnestMoney
open Surety (Moment)
variable {K P : Type}

def price : EarnestMoney.File String String :=
  {contract := "покупка",giver := "клиент",taker := "магазин",cash := "руб",
   purpose := .price,payments := [("чек",⟨"покупка","руб","клиент","магазин",⟨1,1⟩,50,.underClause⟩)]}

def ask (d : Nat) (k : Kind) (written : Bool) : Observation String String :=
  ⟨⟨1,1⟩,⟨d,1⟩,fun
    | .ok q => q.kind == k && q.paid == 50 && q.hasWrittenText == written
    | .error _ => false⟩

theorem changes :
    check price [ask 1 .advance false,ask 2 .earnest true,ask 3 .advance true] = true ∧
    check price [ask 1 .advance false,ask 2 .earnest false,ask 3 .advance true] = false ∧
    check price [ask 1 .advance true,ask 2 .earnest false] = false := by decide

def preliminary (allowed : Option Bool) :=
  {price with purpose := .conclude "основной" allowed, evidence := {writing := some (⟨1,1⟩,.earnest)}}

theorem preliminary_test :
    ((preliminary (some true)).assess ⟨1,1⟩).map
      (fun q => (q.kind,q.evidenceOfConclusion,q.security.map SecurityFor.bound)) =
      .ok (.earnest,some "покупка",some .both) ∧
    ((preliminary (some false)).assess ⟨1,1⟩).map Qualification.kind = .ok .unallocated ∧
    (preliminary none).assess ⟨1,1⟩ = .error .specialLaw ∧
    onConclusion (.conclude "основной" (some true)) .earnest false .interpretationRequired =
      .error .disposition := by
  repeat' first | apply And.intro | rfl

end Obligations.Audit.BookEarnest
