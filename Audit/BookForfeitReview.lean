import Audit.BookForfeitCases
namespace Obligations.Audit.BookForfeit
open Penalty CurrencyClause
variable {K P : Type}

/-- Only the grounds in chapter 3 §5. A motion here is already admissible. -/
structure Grounds where
  business : Bool
  motion : Bool
  clear : Bool
  exceptional : Bool
  benefit : Bool

def eligible (g : Grounds) (contractual : Bool) :=
  g.clear && (!g.business || (g.motion && (!contractual || (g.exceptional && g.benefit))))

def ordinary (g : Grounds) : Findings where
  debtor := if g.business then .business else .other
  motion := if g.motion then .reasonedFirstInstance else .none
  courtRaisedAndDiscussed := true
  clearlyDisproportionate := g.clear
  exceptionalCase := g.exceptional
  unjustifiedBenefitProved := g.benefit

theorem primary_review (g : Grounds) (c : Bool) :
    (ordinary g).review (if c then .contract else .statute) =
      if eligible g c then .mayReduce else .noGround := by
  rcases g with ⟨b,m,d,e,h⟩
  cases b <;> cases m <;> cases d <;> cases e <;> cases h <;> cases c <;> rfl

theorem disputed (g : Grounds) :
    (ordinary g).review .increasedStatute = .classifyIncrease ↔
      eligible g false ≠ eligible g true := by
  rcases g with ⟨b,m,d,e,h⟩
  cases b <;> cases m <;> cases d <;> cases e <;> cases h <;> decide

theorem classified (g : Grounds) (c : Bool) :
    ({ordinary g with increasedPartTreatedAsContractual := some c} : Findings).review
      .increasedStatute = if eligible g c then .mayReduce else .noGround := by
  rcases g with ⟨b,m,d,e,h⟩
  cases b <;> cases m <;> cases d <;> cases e <;> cases h <;> cases c <;> rfl

end Obligations.Audit.BookForfeit
