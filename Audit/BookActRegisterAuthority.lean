import Audit.BookTermsReport
namespace Obligations.Audit.BookActRegister
open UnilateralExercise UnilateralConsistency BookTerms
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

def statusOf : BusinessRelation → Parties
  | .both => ⟨true,true⟩
  | .actorOnly => ⟨true,false⟩
  | .addresseeOnly => ⟨false,true⟩

abbrev FileAct := History String Unit

def authority (h : FileAct) (o : Option Origin) :=
  let g := h.agreement.grant h.notice.act
  reported (statusOf h.agreement.business) g = some o ∧
    (g.direct = .none → g.clause = true → g.clauseOtherwiseValid = true →
       (h.agreement.business = .addresseeOnly → o = some .contract) ∧
       (h.agreement.business = .actorOnly → (o = some .contract ↔ g.speciallyPermittedClause = true)))

theorem authorityExact (h : FileAct) (o : Option Origin) :
    authority h o ↔ o = h.agreement.origin h.notice.act := by
  have link : classify (statusOf h.agreement.business) = some h.agreement.business := by
    cases h.agreement.business <;> rfl
  have origin := extends_origin h.agreement h.notice.act _ link
  unfold authority
  dsimp only
  constructor
  · intro k
    exact Option.some.inj (k.1.symm.trans origin)
  rintro rfl
  refine ⟨origin,?_⟩
  intro direct clause valid
  obtain ⟨left,right⟩ := mixed _ direct clause valid
  constructor
  · intro a
    rw [a] at origin
    exact Option.some.inj (origin.symm.trans left)
  intro a
  rw [a] at origin
  change reported ⟨true,false⟩ _ = _ at origin
  rw [origin] at right
  simpa using right

def bothPrivate : Parties := ⟨false,false⟩

theorem privateSplit (g : Grant) :
    resolve true bothPrivate g ≠ resolve false bothPrivate g ↔
    g.direct = .none ∧ g.clause = true ∧ g.clauseOtherwiseValid = true ∧
      g.speciallyPermittedClause = false := by
  have u := uncertain bothPrivate g
  simp [reported,bothPrivate] at u
  simpa [bothPrivate] using u

end Obligations.Audit.BookActRegister
