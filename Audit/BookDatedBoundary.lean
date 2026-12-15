import Audit.BookDatedTests
namespace Obligations.Audit.BookEarlySale
open Surety BookFill BookFill.ChargeTests BookSanctionTests
open PersonalLiquidationConsistency (Sequence)
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

def edgeSale := allocation decrease 400

def accountEdge : BookFill.Collection String String edgeSale :=
  ((titleFile limited edgeSale provedIV endDate caseIV).atTime caseIV.received).toOption.get (by rfl)

theorem basicEdge : TitleOK limited edgeSale provedIV endDate caseIV accountEdge := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,(by intro t h; cases h),by decide,by decide,rfl,rfl,rfl,by decide,?_,by rfl,?_⟩
  · refine ⟨rfl,rfl,rfl,by decide,by decide,by decide,rfl,?_,_,_,by rfl,by rfl,by rfl⟩
    intro e mem
    cases mem
  apply AssignmentRiskConsistency.admissible_of_result _ _ _ _ (by rfl)

theorem registeredEdge : TitleOK limited edgeSale provedIV endDate enteredIV accountEdge := by
  refine {basicEdge with registration := ?_}
  refine ⟨rfl,rfl,rfl,by decide,by decide,by decide,rfl,?_,_,_,by rfl,by rfl,by rfl⟩
  intro e mem _
  change e ∈ [registerIV] at mem
  simp at mem
  subst e
  rfl

theorem edgeTitle : title edgeSale :=
  ⟨accountEdge,registeredEdge,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    ((reviewed limited edgeSale provedIV 5 endDate enteredIV examined).toOption.join.get (by rfl)),
    rfl,rfl,rfl,rfl,rfl,rfl⟩


def follows (d : Distribution) := pathLink continued limited d provedIV 5 endDate enteredIV examined

theorem edgeConflict : ¬ follows (allocation decrease 401) := by
  rintro ⟨_,_,_,_,_,_,pos,h,_,_,_,eq,_⟩
  let value := fun d => ((reviewed limited d provedIV 5 endDate enteredIV examined).toOption.join.map
    (fun r => r.assigned))
  have readBack : value (allocation decrease 401) = some 349 := rfl
  dsimp only [value] at readBack
  rw [h] at readBack
  have wrong : pos.assigned = 349 := Option.some.inj readBack
  change pos.assigned = 350 at eq
  omega

theorem pathSame (d s : Distribution) (h : d.remaining.surety = s.remaining.surety) :
    follows d ↔ follows s := by
  rcases d with ⟨_,_,_,_,i⟩
  rcases s with ⟨_,_,_,_,j⟩
  change i = j at h
  subst j
  rfl

variable (part objected intact yes : Bool) (seq : Sequence)
variable (e : Edit) (cash : Nat)

theorem beyond (h : cash = e.face - 1100 + 401) :
    ¬ realized part objected intact yes seq e cash := by
  rintro ⟨_,_,_,_,path,_⟩
  apply edgeConflict
  apply (pathSame (allocation e cash) _ _).mp path
  change 1000 - (cash - (e.face - 1100)) = 599
  omega

theorem shortfall (h : e.face - 1100 + 650 < cash) :
    ¬ realized part objected intact yes seq e cash := by
  rintro ⟨_,_,_,_,⟨_,_,_,_,_,_,pos,_,_,_,_,eq,bal⟩,_⟩
  change pos.assigned = 350 at eq
  change pos.assigned + pos.discharged = min 600 (1000 - (cash - (e.face-1100))) at bal
  omega

theorem family105 (a : Damages.DefaultInterest.Accrued) (ok : verified e a)
    (range : cash - (e.face - 1100) = 0 ∨ cash - (e.face - 1100) = 200 ∨
      cash - (e.face - 1100) = 300 ∨ cash - (e.face - 1100) = 400) :
    realized part objected intact yes seq e cash := by
  have h := e.funded
  have live : cash < e.face - 100 := by omega
  have deed : title (allocation e cash) := by
    rcases range with b|b|b|b
    · exact (byBalance _ partialSale (by change 1000 - (cash - (e.face-1100)) = 1000; omega)).mpr fullTitle
    · exact (byBalance _ splitSale (by change 1000 - (cash - (e.face-1100)) = 800; omega)).mpr
        ⟨paidIV,registeredIV,matching.2,continued_link⟩
    · exact (byBalance _ lowSale (by change 1000 - (cash - (e.face-1100)) = 700; omega)).mpr lowTitle
    exact (byBalance _ edgeSale (by change 1000 - (cash - (e.face-1100)) = 600; omega)).mpr edgeTitle
  obtain ⟨acct,v,m,p⟩ := deed
  exact ⟨a,acct,certify _ _ _ _ _ _ _ _ _ ok live v m p⟩

theorem adjacent :
    realized part objected intact yes seq decrease 400 ∧
    ¬ realized part objected intact yes seq decrease 401 :=
  ⟨family105 _ _ _ _ _ _ _ ⟨some 2,some 3,3,3⟩ ⟨rfl,rfl,rfl⟩ (.inr (.inr (.inr rfl))),
    beyond _ _ _ _ _ _ _ rfl⟩

end Obligations.Audit.BookEarlySale
