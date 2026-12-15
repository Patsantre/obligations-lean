import Audit.BookSalesFreeze
namespace Obligations.Audit.BookFill.Sales
open Consistency Composition BookReadings BookChronology Identity
open Surety
variable {Id P I : Type} [DecidableEq Id] [DecidableEq P] {r : Profile}
open Paragraphs ParagraphSources RegistryIdentity BookSuretyPayment
set_option maxHeartbeats 1500000
variable {X : Type} {V : X → Type} (p : ConsecutivePayments Id P)
  (o z : PostedPayments Id P) (a b other : Nat) (cut : Moment) (day amount : Nat)
  (d : Rest Id P V)
local notation "R" => refsAt (location p cut day d)
local notation "W" => whole p o a b other cut day amount d
local notation "Z" => whole p z a b other cut day amount d

variable (t : BookColumns.Table (refsAt (location p cut day d)) (Lawsuits Id P) (Key ⊕ X) (Value V))
local notation "F" => BookColumns.book R t
local notation "A" => assess (stamp cut day ([] : Lawsuits Id P)) r

def ask (profile : Profile) (q : Paragraph) : Question :=
  let slot := index R (q,())
  ⟨number R slot,(F).args slot,inputs R F (assess (stamp cut day ([] : Lawsuits Id P)) profile) slot⟩

def reports (profile : Profile) (msg : Paragraph → Identity.Reply) :=
  ∃ y, Witness (registry R (BookColumns.plan R t) (domain (histories cut day) profile))
      (assess (stamp cut day ([] : Lawsuits Id P)) profile) y ∧
    ∀ q : Paragraph, (⟨number R (index R (q,())),(F).args (index R (q,())),y.2 (q,())⟩ : Identity.Reply) = msg q

variable {rows : List (Notice Id)} {c : Identity.Case Id P sarbash} (batch : Batch c rows)
local notation "D" => rest c.terms c.rows
local notation "Old" => whole c.p c.out c.a c.b c.other c.cut c.day c.amount D
local notation "New" => whole c.p (actual batch) c.a c.b c.other c.cut c.day c.amount D
local notation "M" => initialTable c.p c.cut c.day D

theorem starting : (M) New = (M) Old := by
  apply same_start
  rw [batch.summary]
  exact (unchanged batch.base batch.pool batch.lots).1

theorem same_question (q : Paragraph) :
    query (build batch) [] q = query c [] q :=
  by
    have h := congrArg (fun tab => ask c.p c.cut c.day D tab sarbash q) (starting batch)
    exact h

theorem carry (y : (planOf c).Result) (base : runAt c [] y) :
    ∃ z, runAt (build batch) [] z ∧ ∀ q, reply (build batch) z q = reply c y q := by
  have ready : reports c.p c.cut c.day D ((M) Old) sarbash (reply c y) := ⟨y,base.1,fun _ => rfl⟩
  rw [← starting batch] at ready
  obtain ⟨z,w,hit⟩ := ready
  refine ⟨z,⟨w,?_⟩,hit⟩
  intro q fixed
  rw [same_question]
  exact (hit q).trans (base.2 q fixed)

end Obligations.Audit.BookFill.Sales
