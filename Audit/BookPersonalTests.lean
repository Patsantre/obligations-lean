import Audit.BookPersonalMove
namespace Obligations.Audit.BookPersonal
open ClaimTransfer
variable {K P I : Type} [DecidableEq K] [DecidableEq P]

open ClaimTransferExamples (lease)
def file (ch : Character) (law consent : Bool) :=
  let p := lease.proposal
  {lease with claim := {lease.claim with character := ch}
              proposal := {p with route := if law then .byLaw .succession true else .agreement true true
                                  consent := if consent then some ⟨p.id,lease.claim.debtor,p.move.toParty,⟨6,8⟩⟩ else none}}

def result (ch : Character) (law consent : Bool) :=
  let f := file ch law consent
  let cut : Surety.Moment := ⟨10,0⟩
  let c := BookCosts.costs true false ⟨80,20⟩ ⟨10,40⟩ 10 5
  do
    let a ← f.atTime cut
    let h ← f.mainHistory cut
    let b ← c.atTime f cut
    return (a.finding,a.holder == lease.claim.creditor,a.remaining,h.moves.length,b.solidary.remaining)

set_option maxRecDepth 8192
theorem support : result .maintenance false true = .ok (.personal,true,10000,0,0) := by rfl
theorem harm : result .lifeOrHealth true false = .ok (.personal,true,10000,0,0) := by rfl
theorem regular : result .ordinary false false = .ok (.passed,false,10000,1,45) := by rfl

end Obligations.Audit.BookPersonal
