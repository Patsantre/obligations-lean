import Audit.BookChoiceTests
namespace Obligations.Audit.BookFill.Sales
open Consistency Composition BookReadings BookChronology Identity
open Surety
variable {Id P I : Type} [DecidableEq Id] [DecidableEq P] {r : Profile}

open BookSuretyPayment
variable (d : Identity.Case Id P r) (out : PostedPayments Id P) (amount : Nat)
local notation "D" => rest d.terms d.rows
local notation "R" => refsAt (location d.p d.cut d.day D)
local notation "W" => whole d.p out d.a d.b d.other d.cut d.day amount D
set_option maxHeartbeats 1500000

theorem detailed105 (journal : out.file.journal = d.out.file.journal) :
    works R (BookColumns.plan R W) (histories d.cut d.day) r := by
  have good := d.good
  rw [all_paragraphs,all105 _ _ _ _ _ _ _ _ _ _ d.ord] at good ⊢
  constructor
  · unfold matchesLast
    rw [journal]
    exact good.1
  intro xs
  obtain ⟨ready,m,_,o,eq,fit⟩ := good.2 xs
  let n := lo amount (summaryOf out d.cut d.day xs)
  refine ⟨(ready_iff ..).mpr ((ready_iff ..).mp ready),n,?_,setSurviving o n,?_,?_⟩
  · exact (range ..).mp (endpoints d.cut d.day amount _ (summary_ok out d.cut d.day xs).2).1
  · funext k
    cases k <;> first | rfl | exact congrFun eq _
  exact (fits_iff ..).mpr (static_move d.fixed d.terms xs xs r o n ((fits_iff ..).mp fit))

def detail (journal : out.file.journal = d.out.file.journal)
    (debt : out.file.loan.id = d.out.file.loan.id)
    (bond : out.file.terms.id = d.out.file.terms.id)
    (collect : out.file.collectiblePrincipal d.day d.p.demand none d.p.imputation = .ok amount) :
    Identity.Case Id P r :=
  {d with
    out := out,amount := amount,debt := debt.trans d.debt,
    undertaking := bond.trans d.undertaking,now := collect,good := detailed105 d out amount journal}

end Obligations.Audit.BookFill.Sales
