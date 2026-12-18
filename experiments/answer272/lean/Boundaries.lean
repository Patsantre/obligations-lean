import ScopeProof

/-!
Сторона доказательства. Контрольные ограничения Б.5 выражены независимо
от чтения входа в правилах. Колонка «проверено» относится ко всем фактам
сетки, в том числе к невозможным историям. -/
namespace Ledger.Audit
set_option autoImplicit false

def totalDomain : Boundary := fun _ => none
def notifyDomain : Boundary
  | [_,_,_,_,_,_,_,1,1] => some .evidence
  | _ => none
def recourseDomain : Boundary
  | [_,d,_,_,_,_,docs,rights,secured] =>
    if docs ≤ 3650 ∧ rights ≤ 3650 ∧
       (d ≥ 2 ∨ docs + rights = 0) ∧ (rights = 0 ∨ secured = 1)
    then none else some .posting
  | _ => some .shape
def refusalDomain : Boundary
  | [_,_,_,_,_,_,4,0,_] => some .evidence
  | _ => none
def abuseDomain : Boundary
  | [_,_,_,_,_,_,_,a,b,c] =>
    if b = 0 ∨ (a = 1 ∧ c = 0) then none else some .detached
  | _ => some .shape
def intervalDomain : Boundary
  | [_,_,_,_,_,_,a,b,_] => if a ≤ b then none else some .impossible
  | _ => some .shape
def damagesDomain : Boundary
  | [_,_,_,s,_,_,cost,baseline,part,link] =>
    if link = 0 ∨ s < 23 ∨ part = 0 ∨ baseline+part ≤ cost then none else some .posting
  | _ => some .shape
def estateDomain : Boundary
  | [_,d,_,_,_,_,assets,earlier,payment] =>
    if (if d < 6 then earlier else earlier+payment) ≤ assets then none else some .posting
  | _ => some .shape
def knowledgeDomain : Boundary
  | _::d::_::s::_ => if d ≤ s then none else some .time
  | _ => some .shape
def awardDomain : Boundary
  | [_,_,_,s,_,_,asked,intent,award] =>
    if s < 20 ∨ award = 0 ∨ (asked = 1 ∧ (intent = 1 ∨ award = 80000))
      then none else some .evidence
  | _ => some .shape
def cessionDomain : Boundary
  | [_,_,_,_,_,_,basis,opens,maturity] =>
    if basis ≤ opens ∧ (maturity = 0 ∨ maturity ≥ opens) then none else some .impossible
  | _ => some .shape
end Ledger.Audit
