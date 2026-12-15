import Audit.BookTermsExpenses
import Audit.UnilateralConsistency
namespace Obligations.Audit.BookTerms
open Consistency Composition

open UnilateralExercise

structure Parties where
  actor : Bool
  other : Bool
  deriving DecidableEq

def classify (p : Parties) : Option BusinessRelation :=
  match p.actor,p.other with
  | true,true => some .both
  | true,false => some .actorOnly
  | false,true => some .addresseeOnly
  | false,false => none

/-- Отдельные реконструкции для пары без предпринимателей.
Различие касается только опоры на обычную договорную оговорку. -/
def resolve (extendClause : Bool) (p : Parties) (g : Grant) : Option Origin :=
  match g.direct with
  | .mandatory => some .mandatoryLaw
  | .dispositive => some .dispositiveLaw
  | .none =>
    if g.clause && g.clauseOtherwiseValid &&
        (p.other || (!p.actor && extendClause) || g.speciallyPermittedClause)
    then some .contract else none

/-- none снаружи означает расхождение реконструкций, some none — нет основания. -/
def reported (p : Parties) (g : Grant) : Option (Option Origin) :=
  if resolve true p g = resolve false p g then some (resolve true p g) else none

theorem uncertain (p : Parties) (g : Grant) :
    reported p g = none ↔ p.actor = false ∧ p.other = false ∧ g.direct = .none ∧
      g.clause = true ∧ g.clauseOtherwiseValid = true ∧ g.speciallyPermittedClause = false := by
  rcases p with ⟨a,b⟩
  cases a <;> cases b <;> cases h : g.direct <;> simp [reported,resolve,h]
  cases g.clause <;> cases g.clauseOtherwiseValid <;> cases g.speciallyPermittedClause <;> decide

theorem extends_origin {P A : Type} (a : Agreement P A) (act : A) (p : Parties)
    (link : classify p = some a.business) :
    reported p (a.grant act) = some (a.origin act) := by
  rcases p with ⟨x,y⟩
  cases x <;> cases y <;> simp [classify] at link <;>
    cases h : (a.grant act).direct <;> simp [reported,resolve,Agreement.origin,← link,h]

theorem mixed (g : Grant) (direct : g.direct = .none) (clause : g.clause = true)
    (valid : g.clauseOtherwiseValid = true) :
    reported ⟨false,true⟩ g = some (some .contract) ∧
    (reported ⟨true,false⟩ g = some (some .contract) ↔ g.speciallyPermittedClause = true) := by
  simp [reported,resolve,direct,clause,valid]

end Obligations.Audit.BookTerms
