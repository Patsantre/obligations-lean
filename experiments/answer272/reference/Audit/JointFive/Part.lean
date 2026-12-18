import Audit.Trial272.Priority
import Audit.BookTermsParts

/-!
Глава 1 § 2 и глава 2 § 5. Применимость конкретного вопроса и применимость
нормы по источнику различны. Ни один ответ не означает совершения платежа.
-/
namespace Obligations.Audit.JointFive.Part
open Trial272 PartialPerformance PartialPerformanceConsistency BookTerms

structure OfferFacts where
  total : Nat
  offered : Nat
  divisible : Bool
  simultaneous : Bool
  permission : Bool
  special : Bool := false
  nature : Bool := false
  deriving DecidableEq, Repr

inductive Decision where
  | outside
  | mayRefuse
  | mustAccept
  deriving DecidableEq, Repr

def source (f : OfferFacts) :=
  Priority.activeGeneral .enrichment f.special f.nature

def admissiblePart (f : OfferFacts) : Bool :=
  source f && division f.divisible f.simultaneous == .divisible &&
    0 < f.offered && f.offered < f.total

def decideOffer (f : OfferFacts) : Decision :=
  if admissiblePart f then
    if f.permission then .mustAccept else .mayRefuse
  else .outside

def Decision.number : Decision → Nat
  | .outside => 0
  | .mayRefuse => 1
  | .mustAccept => 2

def required (f : OfferFacts) : Nat :=
  if decideOffer f == .mustAccept then f.offered else 0

def asHistory (f : OfferFacts) (cut known : Surety.Moment) :
    Consistency.Assessment History Unit :=
  ⟨⟨⟨f.special = true, f.nature = true, fun s _ => s = .custom ∧ f.permission = true⟩,
    ⟨f.total,f.offered⟩⟩, cut, known, ()⟩

def anchored (f : OfferFacts) (cut known : Surety.Moment) :=
  restricted (division f.divisible f.simultaneous) (asHistory f cut known)

def Decision.inModel : Decision → Outcome
  | .outside => .outside311
  | .mayRefuse => .refusalAllowed
  | .mustAccept => .acceptanceRequired

end Obligations.Audit.JointFive.Part
