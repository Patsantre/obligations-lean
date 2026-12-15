import Audit.BookNoticeReply
namespace Obligations.Audit.BookFill.Sales.Timed
open Consistency Composition BookReadings BookChronology Identity Events Surety
variable {Id P I : Type} [DecidableEq Id] [DecidableEq P]

open Origin
structure Issue (a : Archive P) (rows : List (Notice String)) (r : Profile) where
  trial : Trial a r
  data : Summary String P
  deal : Resale String P
  facts : DealFacts String P
  order : Order
  trace : ∀ x h, let d := (trial.compile x h).book
    let part := initial d.p deal order data
    compute d.p rows d.cut d.day trial.q.interest.cut.day deal order = some (data,d.amount) ∧
    d.out = groupedAt d.p deal order data ∧
    ResaleOK d.p part deal data.first.sold.day d.cut ∧
    sameDocument d.p part deal d.cut facts ∧
    query d [] resaleRoot = ⟨resaleRoot,transferArgs String P,assigned d.p part deal⟩

variable {a : Archive P} {rows : List (Notice String)}
  (ds : I → Issue a rows sarbash) (f : Policy P)
def submissions (i : I) := (ds i).trial
local notation "S" => applyPolicy (submissions ds) f
local notation "C" => books S

noncomputable def certified (i : I) : Record String P := by
  let t := (ds i).trial
  have h := (ds i).trace _ (selection _ t.valid (f (courtId t.q))).1
  exact ⟨(C) i,rows,t.q.interest.cut.day,(ds i).data,(ds i).deal,(ds i).facts,(ds i).order,
    ((compute_exact ..).mp h.1).1,h.2.1,h.2.2.1,h.2.2.2.1⟩

theorem certified105 : joint (certified ds f) (ties S) :=
  choices105 (submissions ds) f _ (Eq.refl C) (fun _ _ _ => Eq.refl rows)

theorem certified_row (i : I) : authentic (certified ds f i) :=
  let t := (ds i).trial
  ((ds i).trace _ (selection _ t.valid (f (courtId t.q))).1).2.2.2.2

theorem certified_reply (i : I) (xs : Lawsuits String P)
    (y : (planOf (updated (certified ds f i))).Result)
    (w : Witness (planOf (updated (certified ds f i))).model
      ((planOf (updated (certified ds f i))).view xs) y) :
    let b := certified ds f i
    reply (updated b) y resaleRoot =
      ⟨resaleRoot,transferArgs String P,some (assignedValue (initial b.source.p b.deal b.order b.data) b.deal)⟩ :=
  actual_reply _ (certified_row ds f i) xs y w

end Obligations.Audit.BookFill.Sales.Timed
