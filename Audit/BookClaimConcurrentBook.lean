import Audit.BookClaimConcurrentRun
namespace Obligations.Audit.BookClaimConcurrentBook
open BookClaimSetoff (Timing basisDay)
open BookClaimSetoffCase (data link u balances)
open BookClaimMixedTests (r)
open BookClaimRationalOrder (Trial)
open BookClaimCessionTests (buyer)
open BookOverdue (day)
open BookPointLinks (Receipt)
open BookClaimOpening (Key source)
open AssignedSetoff (Reading)
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
open BookClaimBook BookClaimHistory
open Discharge
open Subsidiary (Portion)
open BookClaimHistoryRun BookClaimHistoryRows BookClaimHistoryRead BookClaimHistoryPosition
open Delay (Side)
open BookClaimHistoryCalc PortionPartitionConsistency
open BookClaimHistoryCover
open Delay (Case Entry)
open Surety (Moment)
open BookClaimCredits BookClaimCreditsPosition
open BookClaimCreditsDates
open BookClaimCreditsEvents
open BookClaimCreditsRead
open BookClaimConcurrent
open BookClaimConcurrentRun
variable (k z w : Nat) (s : Timing) (law pact : Option Bool)

def tag := "зачёт/1/n/0"
def leg (z w : Nat) : Portion := ⟨z,z+w⟩
def passive := offset main tag 12 (leg z w)
def active := offset reverseKey tag 12 (leg 0 w)
def combined : Ledger :=
  let l := ledger k z s law pact
  {l with records := active w :: passive z w :: l.records}
def extra := ending (base k).case tag 12 (leg z w)
def together := ends (base k) (first k z) ++ [extra k z w]
def target := plain main (290*k) 10 20 (together k z w)

theorem path (pos : 0 < k) (le : z ≤ 29*k) :
    let rs := passive z w :: first k z
    fresh rs (passive z w) ∧ rs.eraseDups = rs ∧
    Path (base k) main rs (init (base k).case tag (leg z w)) (first k z) (target k z w) := by
  simp only [target,together,first,front]
  split <;> split
  all_goals first | omega | skip
  all_goals simp only [List.cons_append,List.nil_append]
  all_goals refine ⟨?_,rfl,?_⟩
  all_goals first | solve | simp (config := {decide := true}) [fresh,passive,offset,a,b,c,item,tag] | skip
  all_goals simp only [base,a,b,c,passive,offset,tag]
  all_goals postRows

theorem histories (pos : 0 < k) (le : z ≤ 29*k) (bound : w ≤ k) :
    let l := combined k z w s law pact
    l.history main (day 20) (day 20) = .ok (target k z w) ∧
    snapshot l price (sale k) 20 (second k) := by
  obtain ⟨a,b,_⟩ := picks k z s law pact pos le
  have m : pick (combined k z w s law pact) main 20 = passive z w :: first k z := congrArg (passive z w :: ·) a
  have p : pick (combined k z w s law pact) price 20 = second k := b
  obtain ⟨u,v,q⟩ := path k z w pos le
  exact ⟨posted (base k) (combined k z w s law pact) main _ tag (leg z w) (first k z)
    (target k z w) rfl rfl rfl rfl rfl m u rfl (range _ _ _ _ _ (by omega) (by omega)) rfl v q,
    history (sale k) (combined k z w s law pact) price _ _ _ rfl rfl rfl rfl rfl rfl p (salePath k pos)⟩

end Obligations.Audit.BookClaimConcurrentBook
