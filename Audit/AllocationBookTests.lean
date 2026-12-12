import Audit.AllocationBook

/- Проверка ведомости из четырёх самостоятельных позиций. Общий итог
проведённых сумм задан как наблюдение, очередность удовлетворения не задана. -/
namespace Obligations.Audit.AllocationBookTests
open Consistency Composition AllocationUses AllocationSearch AllocationSecurity
open GuaranteeResponseConsistency.Liability PenaltyConsistency SuretyConsistency

inductive Field where | penalty | filing | loss | balance
  deriving DecidableEq

def ids := [Field.penalty,.filing,.loss,.balance]
def base : Bounds Field := ⟨fun _ => 0,fun _ => 100⟩
structure History where
  decision : CourtHistory
  demand : FilingBounds
  damage : GuaranteeLossConsistency.History
  account : Account

abbrev Reading := Penalty.MinimumUnitReading
def facts (amount : Nat) (r : Reading) : Assessment History Reading :=
  let findings : Penalty.Findings :=
    {debtor := .other, courtRaisedAndDiscussed := true, clearlyDisproportionate := true}
  ⟨⟨⟨⟨.contract,amount⟩,findings,0⟩,⟨9,3,5,1⟩,⟨⟨4,3,2⟩,7,none⟩,
    ⟨0,0,12,some 7,.unresolved,2⟩⟩,⟨10,0⟩,⟨10,0⟩,r⟩

def decision : Projection History Reading CourtHistory Reading := ⟨History.decision,id⟩
def demand : Projection History Reading FilingBounds Unit := ⟨History.demand,fun _ => ()⟩
def loss : Projection History Reading GuaranteeLossConsistency.History Unit := ⟨History.damage,fun _ => ()⟩
def account : Projection History Reading Account Unit := ⟨History.account,fun _ => ()⟩

def uses : Field → Use Field History Reading
  | .penalty => courtUse base .penalty decision
  | .filing => filing base .filing demand
  | .loss => lossUse base .loss loss .bank
  | .balance => chargeUse base .balance account

def rows (a : Assessment History Reading) : Field → List (Bounds Field)
  | .penalty => [sanction base .penalty (range (decision a))]
  | .filing => [filed base .filing a.history.demand]
  | .loss => [portionRow base .loss .bank a.history.damage]
  | .balance => balances base .balance a.history.account

theorem marked (n : Nat) (r : Reading) (j : Field) :
    AllocationBook.Standard ids base (facts n r) (uses j) := by
  cases j with
  | penalty => exact .penalty _ decision (.head _) ⟨rfl,rfl⟩
  | filing => exact .surety _ demand (by simp [ids]) (by change 3 ≤ 5; decide)
  | loss => exact .loss _ loss .bank (by simp [ids]) ⟨by change 7 ≤ 9; decide,fun _ h => by contradiction⟩
  | balance => exact .charge _ account (by simp [ids])

theorem represent (n total : Nat) (r : Reading) (j : Field) :
    Represents ids total base (uses j) (facts n r) (rows (facts n r) j) := by
  cases j with
  | penalty => exact sanction_ok ids total base .penalty _ decision (.head _) ⟨rfl,rfl⟩
  | filing => exact filing_ok ids total base .filing _ demand (by simp [ids])
  | loss =>
    exact loss_ok ids total base .loss (facts n r) loss .bank (by simp [ids])
      ⟨by change 7 ≤ 9; decide,fun _ h => by contradiction⟩
  | balance => exact charge_ok ids total base .balance _ account (by simp [ids])

def plans (n total : Nat) (r : Reading) := search ids total (rows (facts n r)) ids base

theorem ledger (n total : Nat) (r : Reading) :
    (∃ o, Witness (AllocationUses.model ids total base (facts n r) uses) (facts n r) o) ↔
      ∃ x, x ∈ plans n total r := by
  rw [AllocationBook.complete]
  exact (search_exact ids total base (facts n r) uses (by simp [ids,ReturnCapacity.distinct])
    ids (fun j _ => by cases j <;> simp [ids]) _ (fun j _ => represent n total r j)).2.symm

def showPlan (x : Field → Nat) := (x .penalty,x .filing,x .loss,x .balance)

theorem computed :
    (plans 1 10 .bookGap).map showPlan = [(0,3,2,5)] ∧ plans 1 10 .keepMinimum = [] ∧
    (plans 6 16 .bookGap).map showPlan = [(5,4,2,5),(1,3,2,10)] := ⟨rfl,rfl,rfl⟩

theorem gap_kept :
    let a := facts 1 .bookGap
    ∃ o, Witness (AllocationUses.model ids 10 base a uses) a o ∧
      o.1 .penalty = 0 ∧ o.2 ⟨.penalty,trivial⟩ = none := by
  obtain ⟨o,w⟩ := (ledger 1 10 .bookGap).mpr ⟨_,List.Mem.head _⟩
  refine ⟨o,w,?_⟩
  obtain ⟨⟨fit,_,links⟩,all⟩ := (Family.witness_iff ..).mp
    ((ParagraphSources.Applications.witness_iff ..).mp w)
  let j : Active (facts 1 .bookGap) uses := ⟨.penalty,trivial⟩
  have eq := no_amount ids base .penalty (facts 1 .bookGap) decision (.head _)
    ⟨rfl,rfl⟩ rfl o.1 fit (o.2 j) (all j trivial) (links j)
  exact ⟨eq.2,eq.1⟩

theorem alternative_excluded :
    ¬∃ o, Witness (AllocationUses.model ids 10 base (facts 1 .keepMinimum) uses)
      (facts 1 .keepMinimum) o := by
  rw [ledger,computed.2.1]
  simp

theorem ordinary :
    ∃ o, Witness (AllocationUses.model ids 16 base (facts 6 .bookGap) uses)
      (facts 6 .bookGap) o :=
  (ledger ..).mpr ⟨_,List.Mem.head _⟩

end Obligations.Audit.AllocationBookTests
