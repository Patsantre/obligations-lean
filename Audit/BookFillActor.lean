import Audit.BookFillOffsetTests
namespace Obligations.Audit.BookFill
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party X : Type} {V : X → Type}
variable [DecidableEq Id] [DecidableEq Party]
  (p : ConsecutivePayments Id Party) (q : BookSanctions.Case Id Party)
  (terms : Terms) (xs : Lawsuits Id Party)

variable (u : PerformerConsistency.History Id Party) (f : Moment → Responsibility.Facts Id)
  (closed : Option Moment)

def faultRoot : Paragraph := ⟨.liability,9⟩
def actorRoot : Paragraph := ⟨.liability,10⟩

def actorAt : Assessment (PerformerConsistency.History Id Party) Unit :=
  ⟨u,q.interest.cut,q.interest.knownThrough,()⟩

def claim : Responsibility.Case Id Party := ⟨(BookSanctions.file q).ref,f,closed⟩

def faultAt : Assessment (ResponsibilityConsistency.History Id Party) Unit :=
  ⟨⟨claim q f closed,BookSanctions.file q,(BookSanctions.account q).incident⟩,
    q.interest.cut,q.interest.knownThrough,()⟩

def charged := (BookSanctions.account q).incident.responsibleOn (BookSanctions.file q).ref.occurred.day
def found := ((claim q f closed).decide (BookSanctions.file q).ref.occurred q.interest.knownThrough).liability

def actorOK := (PerformerConsistency.model Id Party).admissible (actorAt q u)
def faultOK := (ResponsibilityConsistency.model Id Party).admissible (faultAt q f closed)

abbrev Schedule := Penalty.Liability × (Nat → Option Penalty.Liability)

def billed : Schedule :=
  let first := (BookSanctions.file q).ref.occurred.day
  (charged q,fun d => if first < d ∧ d ≤ q.interest.cut.day then
    some ((BookSanctions.account q).incident.responsibleOn d) else none)

def examined (initial : Penalty.Liability) : Schedule :=
  let first := (BookSanctions.file q).ref.occurred.day
  (initial,fun d => if first < d ∧ d ≤ q.interest.cut.day then
    some (((claim q f closed).decide ⟨d,0⟩ q.interest.knownThrough).liability) else none)

theorem daily :
    examined q f closed (found q f closed) = billed q ↔
      found q f closed = charged q ∧
      ∀ d, (BookSanctions.file q).ref.occurred.day < d → d ≤ q.interest.cut.day →
        ((claim q f closed).decide ⟨d,0⟩ q.interest.knownThrough).liability =
          (BookSanctions.account q).incident.responsibleOn d := by
  constructor
  · intro h
    refine ⟨congrArg Prod.fst h,fun d a b => ?_⟩
    have e := congrFun (congrArg Prod.snd h) d
    simpa [examined,billed,a,b] using e
  rintro ⟨h,g⟩
  refine Prod.ext h ?_
  funext d
  dsimp only [examined,billed]
  split
  · rename_i hit
    exact congrArg some (g d hit.1 hit.2)
  rfl

def connected :=
  (∃ a, Witness (PerformerConsistency.model Id Party) (actorAt q u) a ∧
    a.claim = (BookSanctions.file q).ref) ∧ examined q f closed (found q f closed) = billed q

abbrev AttributionPair (Id Party : Type) := Damages.Ref Id Party × Schedule
def actorKind (Id Party : Type) (V : X → Type) : Option X → Type
  | none => AttributionPair Id Party
  | some k => V k

abbrev chain (Id Party : Type) (V : X → Type) := resultKind (actorKind Id Party V)
abbrev accountFields (Id Party : Type) (V : X → Type) := fields Id Party (chain Id Party V)

def actorLine (V : X → Type) (y : AttributionPair Id Party) : Report Id Party (chain Id Party V)
  | .inr (some (.inr (some (some none)))) => some y
  | _ => none

def actorItem (V : X → Type) : Item Id Party (accountFields Id Party V) actorRoot :=
  ⟨q.interest.cut,q.interest.knownThrough,⟨Id,Party,inferInstance,inferInstance,PUnit.unit⟩,
    fun _ => u,fun a => actorLine V (a.claim,billed q)⟩

def faultItem (V : X → Type) : Item Id Party (accountFields Id Party V) faultRoot :=
  ⟨q.interest.cut,q.interest.knownThrough,⟨Id,Party,inferInstance,inferInstance,PUnit.unit⟩,
    fun _ => (faultAt q f closed).history,fun y => actorLine V ((BookSanctions.file q).ref,examined q f closed y)⟩

theorem prepared (act : actorOK q u) (fault : faultOK q f closed) :
    ready (actorItem q u V) terms xs q.reading ∧ ready (faultItem q f closed V) terms xs q.reading := by
  refine ⟨⟨act,?_⟩,⟨fault,?_⟩⟩
  all_goals intro a b _ _ eq; change a = b at eq; rw [eq]

end Obligations.Audit.BookFill
