import Audit.BookProceedsAudit
namespace Obligations.Audit.BookFill.Sales
open Consistency Composition BookReadings BookChronology Identity
open Surety
variable {Id P I : Type} [DecidableEq Id] [DecidableEq P] {r : Profile}
open Events Origin
variable {a : Archive P} {rows : List (Notice String)}

structure Prepared (a : Archive P) (rows : List (Notice String)) (r : Profile) where
  trial : Trial a r
  summary : Summary String P
  deal : Resale String P
  facts : DealFacts String P
  trace : ∀ x h, let d := (trial.compile x h).book
    calculate d.p rows d.cut d.day trial.q.interest.cut.day = some summary ∧
    d.out = Summary.grouped d.p summary ∧ d.amount = summary.amount ∧
    ResaleOK d.p (Summary.split d.p summary) deal summary.first.sold.day d.cut ∧
    sameDocument d.p (Summary.split d.p summary) deal d.cut facts ∧
    review (Summary.pool d.p summary) summary.lots deal.effective = .consistent

variable (ds : I → Prepared a rows sarbash) (f : Policy P)
def trials (i : I) := (ds i).trial
noncomputable def bookAt (i : I) := books (applyPolicy (trials ds) f) i

theorem originAt (i : I) :
    let d := bookAt ds f i
    let s := (ds i).summary
    calculate d.p rows d.cut d.day (ds i).trial.q.interest.cut.day = some s ∧
    d.out = Summary.grouped d.p s ∧ d.amount = s.amount ∧
    ResaleOK d.p (Summary.split d.p s) (ds i).deal s.first.sold.day d.cut ∧
    sameDocument d.p (Summary.split d.p s) (ds i).deal d.cut (ds i).facts ∧
    review (Summary.pool d.p s) s.lots (ds i).deal.effective = .consistent :=
  (ds i).trace _ (selection _ (ds i).trial.valid (f (courtId (ds i).trial.q))).1

noncomputable def issue (i : I) : Batch (bookAt ds f i) rows :=
  let h := originAt ds f i
  expand rows _ _ _ h.1 h.2.1 h.2.2.1

theorem from_sales :
    let expanded := detailed rows (bookAt ds f) (issue ds f)
    JointlyRealizable (simultaneous105 expanded (links expanded) (historiesFrom expanded)
      (ties (applyPolicy (trials ds) f))) :=
  sales105 (trials ds) f rows (issue ds f)

theorem rights (i : I) :
    let d := bookAt ds f i
    let s := (ds i).summary
    let m := (ds i).deal
    let g := (ds i).facts
    let b := Summary.pool d.p s
    let final := Summary.split d.p s
    let initial := atDate b s.lots m.effective
    Witness ClaimTransferConsistency.model (assigned d.p initial m) (assignedValue final m) ∧
    atMove (document d.p final m d.cut g) = some (assignedValue initial m) ∧
    ∀ x ∈ s.lots, x.sold.before m.effective = false →
      sameDocument d.p (afterLot b s.lots x) m d.cut g ∧
      assignedValue (afterLot b s.lots x) m = assignedValue final m := by
  obtain ⟨_,_,_,deal,doc,pass⟩ := originAt ds f i
  have w := (transfer_exact _ _ _ _ _ _ deal).mpr ((review_exact ..).mp pass).2
  exact ⟨w,(original_document _ _ _ _ _ _ _ deal doc).mpr w,
    fun x _ late => every_lot _ _ _ _ _ _ pass doc x late⟩

end Obligations.Audit.BookFill.Sales
