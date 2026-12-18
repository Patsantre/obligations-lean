import Audit.Trial272.Exchange
import Audit.Trial272.Pairing

/-! Два контроля на уровне целой истории. Выдача результата по одному
шагу не заменяет сопоставления всех исполнений или всех переходов. -/
namespace Obligations.Audit.JointFive.History

namespace Delivery
open ReciprocalPerformance BookSynallagma

inductive Second where
  | acceptedHere
  | returned
  | freshSale
  | unresolved
  deriving DecidableEq

/-- Вторая партия либо зачтена по первоначальной продаже, либо
не составляет исполнения по ней. О новой продаже выводов здесь нет. -/
def oldBook : Second → Option Journal
  | .acceptedHere => some cured
  | .returned | .freshSale => some partialSale
  | .unresolved => none

/-- Проверка именно совместимости с окончательным прекращением.
Заявление о приостановлении проверит suit, в том числе на превышение.
Не скрываем самостоятельный вывод об исходном размере иска. -/
def allowed (j : Journal) (day : Nat) (d : Option Declaration) : Bool :=
  match d with
  | none => true
  | some dec =>
    match dec.measure with
    | .suspend => true
    | .refuse =>
      match effect sale (rules .proportional) j day .provider (some dec) with
      | .error _ => false
      | .ok k => decide (delivered sale j day + k ≤ 40 ∧ paid sale j day + k ≤ 40)

def collect (j : Journal) (day q : Nat) (d : Option Declaration) : Option Trial272.Record :=
  if allowed j day d then some (Trial272.Exchange.recover (rules .proportional) j q day d)
  else none

def invoice (lot : Second) (d : Declaration) (day : Nat) :=
  (oldBook lot).bind fun j => collect j day 20 (some d)

def paused : Declaration := {refusedHalf with measure := .suspend}

/-- При действительном окончательном отказе в день вручения проверяются
все срезы до конца выбранной истории. -/
theorem all_cuts (j : Journal) (endDay start : Nat) (d : Declaration) (n : Nat)
    (startBefore : start ≤ endDay) (measure : d.measure = .refuse)
    (ok : effect sale (rules .proportional) j endDay .provider (some d) = .ok n) :
    allowed j endDay (some d) = true ↔ consistentThrough sale j endDay start n := by
  rw [last_iff _ _ _ _ _ startBefore]
  simp [allowed,ok,measure,compatibleCut,show sale.count * sale.unitPrice = 40 from rfl]

theorem full_check (j : Journal) (day q : Nat) (d : Declaration) (n : Nat)
    (ok : effect sale (rules .proportional) j day .provider (some d) = .ok n) :
    (pass sale (rules .proportional) j day .provider q (some d) ∧
      allowed j day (some d) = true) ↔ checked sale (rules .proportional) j day d q := by
  unfold checked
  have pay : exercised sale (rules .proportional) j .customer d.measure d.risk
      d.delivered d.qty day = .ok n := ok
  cases e : d.measure
  all_goals simp only [e] at pay
  all_goals simp [allowed,ok,e,pay,compatibleCut,show sale.count * sale.unitPrice = 40 from rfl]

theorem suspension_keeps_reason (j : Journal) (day q : Nat) (d : Declaration)
    (h : d.measure = .suspend) :
    collect j day q (some d) =
      some (Trial272.Exchange.recover (rules .proportional) j q day (some d)) := by
  simp [collect,allowed,h]

theorem again :
    pass sale (rules .proportional) cured 3 .provider 20 (some refusedHalf) ∧
    invoice .acceptedHere refusedHalf 2 = some [1,0,1,20] ∧
    invoice .acceptedHere refusedHalf 3 = none ∧
    invoice .returned refusedHalf 3 = some [1,0,1,20] ∧
    invoice .freshSale refusedHalf 3 = some [1,0,1,20] ∧
    invoice .unresolved refusedHalf 3 = none ∧
    invoice .acceptedHere paused 3 = some [1,0,1,20] ∧
    effect sale (rules .proportional) cured 3 .provider (some paused) = .ok 0 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> rfl

end Delivery

namespace Transfers
open IndependentGuarantee IndependentGuarantee.Cession BookPair

variable {K P : Type} [DecidableEq K] [DecidableEq P]

def finalParty (p : P) (xs : List (Deal K P)) : P :=
  xs.foldl (fun _ d => d.toParty) p

def beneficiary (b : Terms K P) (cl : AssignmentClause) (date : Surety.Moment)
    (h : MainHistory K P) (p : P) (ds : List (Deal K P)) : Option P :=
  match report b cl date h p ds with
  | .ok .confirmed => some (finalParty p ds)
  | _ => none

theorem iff_ordered (b : Terms K P) (cl : AssignmentClause) (date : Surety.Moment)
    (h : MainHistory K P) (p holder : P) (ds : List (Deal K P)) :
    beneficiary b cl date h p ds = some holder ↔
      finalParty p ds = holder ∧
      ∃ title, h.atTime b date = .ok title ∧ linked b cl date p ds ∧
        Ordered (requests ds date) (recorded title) := by
  rw [← BookPair.complete]
  unfold beneficiary
  cases report b cl date h p ds with
  | error => simp
  | ok r => cases r <;> simp

theorem enough (b : Terms K P) (cl : AssignmentClause) (date : Surety.Moment)
    (h : MainHistory K P) (p holder : P) (ds : List (Deal K P))
    (ok : beneficiary b cl date h p ds = some holder) :
    ∃ title, h.atTime b date = .ok title ∧ ds.length ≤ (recorded title).length := by
  obtain ⟨_,title,log,_,trace⟩ := (iff_ordered ..).mp ok
  exact ⟨title,log,by simpa [requests] using capacity trace⟩

def closed := history [move "фонд" "Б",move "Б" "фонд",move "фонд" "Б"]
def pay (h : MainHistory String String) (ds : List (Deal String String)) :=
  beneficiary g .withoutConsent ⟨14,2⟩ h "фонд" ds

theorem again :
    passed g .withoutConsent ⟨14,2⟩ loop "фонд" [ab,ba,BookPair.again] = true ∧
    pay loop [ab,ba] = some "фонд" ∧
    pay loop [ab,ba,BookPair.again] = none ∧
    pay closed [ab,ba,BookPair.again] = some "Б" ∧
    pay {closed with immediate := []} [ab,ba,BookPair.again] = none := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> rfl

end Transfers
end Obligations.Audit.JointFive.History
