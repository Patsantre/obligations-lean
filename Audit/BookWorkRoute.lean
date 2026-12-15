import Audit.BookElectionCourt
import Audit.AlternativePerformanceConsistency

namespace Obligations.Audit.BookWork
open Consistency Composition Discharge
open ClaimTransfer.Statutory (Evidence)
open Surety (Moment)
variable {P : Type} [DecidableEq P]
variable (file : BookElection.File P) (contract : String)
def moment (index : Nat) : Moment := ⟨file.requested,index⟩
def ref : Damages.Ref String P :=
  ⟨contract,file.work,"нарушение",file.buyer,file.seller,moment file 2⟩
def duty : Duty String P :=
  ⟨{schedule := ⟨ref file contract,⟨file.formed,0⟩,1,[⟨⟨file.deadline,0⟩,1⟩],[],moment file 2⟩},false⟩
def book : Book String P := {duties := [duty file contract]}

def evidence (b : Bool) := Evidence.decided b (moment file 1)
def loss (route : Evidence) : Impossibility.Loss P :=
  {id := "препятствие",target := (duty file contract).target,when := moment file 1,
   occurred := evidence file true,means := ⟨evidence file false,route,evidence file true⟩,
   debtorRisk := .assessed (evidence file false),otherCreditorRisk := evidence file false,
   creditorCausedByFault := evidence file false}

variable (issuer : PublicAct.Issuer P)

def ban (route : Evidence) : PublicAct.Ban P :=
  {id := "запрет",issuer := issuer,target := (duty file contract).target,
   issued := moment file 0,starts := moment file 1,binding := evidence file true,
   prevents := evidence file true,legalAlternative := route,causedByDebtorWrong := evidence file false,
   agreementExcludesRevival := evidence file false,natureExcludesRevival := evidence file false}

def routeAt (route : Evidence) : Assessment (AlternativePerformanceConsistency.History P) Unit :=
  ⟨⟨book file contract,loss file contract route,ban file contract issuer route⟩,
    moment file 2,moment file 2,()⟩

def ready (route : Evidence) :=
  (AlternativePerformanceConsistency.model P).admissible (routeAt file contract issuer route)

theorem required (route : Evidence) (ok : ready file contract issuer route) :
    route.atTime (moment file 2) = some true := by
  obtain ⟨_,_,_,_,_,_,_,_,confirmed,_⟩ := ok
  exact confirmed

def routeLaw (route : Evidence) :=
  ready file contract issuer route ∧
  ∃ r legal, Witness (AlternativePerformanceConsistency.model P)
    (routeAt file contract issuer route) (r,legal) ∧
    r.status = .stillPossible ∧ legal.status = .unaffected ∧
    r.book = (book file contract).throughDate (moment file 2) ∧
    r.loss.target = (duty file contract).target ∧
    (loss file contract route).apply (book file contract) (moment file 2) (moment file 2) = .ok r ∧
    (ban file contract issuer route).assess (book file contract) (moment file 2) (moment file 2) = .ok legal

theorem route_exact (route : Evidence) :
    routeLaw file contract issuer route ↔ ready file contract issuer route := by
  refine ⟨And.left,fun ok => ?_⟩
  obtain ⟨⟨r,legal⟩,w⟩ := AlternativePerformanceConsistency.alternative_realizable _ ok
  have factual := w.2 () () (.factual _) rfl
  have issued := w.2 () () (.legal _) rfl
  obtain ⟨a,b⟩ := w.1
  dsimp only at a b
  refine ⟨ok,r,legal,w,?_,?_,?_,?_,factual,issued⟩
  all_goals simp only [a,b] <;> rfl

end Obligations.Audit.BookWork
