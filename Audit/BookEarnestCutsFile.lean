import Audit.BookCloseCutsComplete
import Audit.BookReserveTests
namespace Obligations.Audit.BookEarnestCuts
open EarnestMoney EarnestMoney.Settlement SecurityPayment
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option quotPrecheck false

def source : Evidence := {writing := some (⟨44,1⟩,.earnest)}
def sale (e : Evidence) : EarnestMoney.File Nat Nat :=
  {contract := 101,giver := 1,taker := 2,cash := 7,purpose := .price,evidence := e,
   payments := [(61,⟨101,7,1,2,⟨43,1⟩,50,.underClause⟩)]}

def kind (e : Evidence) (t : Surety.Moment) :=
  ((sale e).assessThrough ⟨43,1⟩ t).map Qualification.kind

def settle (e : Evidence) (rate : Measure) (basis : Option OffsetBasis) :=
  (closeContract (sale e) ⟨101,⟨45,1⟩,.nonperformance (some 1)⟩
    (BookDouble.facts rate (some true) basis) ⟨46,1⟩).map fun
      | some (.settled a) =>
        some (a.capital.gross,a.retainedAsSanction,a.sanction.gross,a.damages.gross)
      | _ => none

def security (bankFirst : Bool) (loss r : Nat) : SecurityPayment.File Nat Nat :=
  let bank : Rule Nat := {debt := 17,condition := 5}
  let damage : Rule Nat := {debt := 101,condition := 5}
  {terms := {id := 200,giver := 1,holder := 2,asset := .money 7, starts := ⟨42,2⟩,
             priorityAgreed := true,initial := 40,rules := if bankFirst then [bank,damage] else [damage,bank],
             changes := [(5,.releaseUpTo r)]}
   journal := [⟨200,62,⟨42,3⟩,.receipt ⟨1,2,.money 7,40,.fund⟩⟩,
               ⟨200,63,⟨42,4⟩,.arises ⟨17,1,2,.money 7,17,.payment⟩⟩,
               ⟨200,64,⟨46,2⟩,.arises ⟨101,1,2,.money 7,loss,.loss⟩⟩,
               ⟨200,65,⟨47,0⟩,.fact 5⟩,⟨200,66,⟨48,0⟩,.endCoverage⟩]}

def snapshot (first : Bool) (loss r : Nat) :=
  ((security first loss r).atTime ⟨48,1⟩).map fun s =>
    (s.fund.toReturn,s.fund.used,(s.debts.lookup 17).map DebtAccount.remaining,
      (s.debts.lookup 101).map DebtAccount.remaining)


def undecided (r : Nat) :=
  let f := security true 30 r
  {f with terms := {f.terms with priorityAgreed := false}}

theorem records :
    snapshot true 30 6 = .ok (6,34,some 0,some 13) ∧
    snapshot false 30 6 = .ok (6,34,some 13,some 0) ∧
    snapshot true 55 6 = .ok (6,34,some 0,some 38) ∧
    snapshot false 55 6 = .ok (6,34,some 17,some 21) ∧
    (undecided 6).atTime ⟨48,1⟩ = .error .allocation :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem byCause :
    settle source .ordinary none = BookDouble.read BookDouble.giver (BookDouble.facts .ordinary none none) ∧
    settle source BookDouble.half (some .deposit) = .ok (some (25,25,0,.ok 30)) ∧
    settle source BookDouble.half (some .awardedSanction) = .ok (some (25,25,0,.ok 55)) ∧
    settle source BookDouble.half none = .ok (some (25,25,0,.error .offsetBasis)) :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem ordinary : settle source .ordinary none = .ok (some (0,50,0,.ok 30)) :=
  by rw [byCause.1,BookDouble.standard.2.2.2.1]

end Obligations.Audit.BookEarnestCuts
