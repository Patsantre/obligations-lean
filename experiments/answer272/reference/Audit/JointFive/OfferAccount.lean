import Audit.JointFive.Part
import Audit.JointFive.Ledger
import Audit.Trial272.Linked
import Audit.Trial272.SuretyForm
import Audit.Trial272.SuretyScope

/-! Адаптеры предметных вопросов. Декодирование ограничено схемой
соответствующей истории. Номер опыта здесь не является фактом. -/
namespace Obligations.Audit.JointFive.Replay
open Trial272

def enrichment (ev : Input) : Outcomes :=
  match ev.history.2 with
  | [spec,nature,n,custom] =>
    let f : Part.OfferFacts := ⟨100,n,true,false,on custom,on spec,on nature⟩
    let answer := Part.decideOffer f
    one [bit (Part.source f),bit (answer == .mayRefuse),bit (answer == .mustAccept),Part.required f]
  | _ => []

/-- Первая проекция сначала устанавливает допустимость предмета
и при ней запускает прежний расчёт обогащения. Вторая использует
критерий для части. Сохраняется отдельная сверка двух результатов. -/
def partialOffer (ev : Input) : Outcomes :=
  match ev.history.2 with
  | [physical,together,n,permit] =>
    let f : Part.OfferFacts := ⟨100,n,on physical,on together,on permit,false,false⟩
    let (a,x) := if BookTerms.division f.divisible f.simultaneous == .divisible then
        Linked.Return.simple n f.permission else (0,0)
    let b := (Part.decideOffer f).number
    let y := Part.required f
    one [a,b,bit (a == b && x == y),y]
  | _ => []

def partArithmetic (ev : Input) : Outcomes :=
  match ev.history.2 with
  | [physical,together,n,permit] =>
    let use := bit (n != 0 && n < 100) * physical * (1-together)
    let a := (1+permit)*use
    one [a,a,1,n*permit*use]
  | _ => []

def entry (ev : Input) : Option (Ledger.View × List Ledger.Payment) :=
  match ev.history.2 with
  | [paid,under,time] =>
    let r := Ledger.contribution Ledger.pair 1 7 paid (atDay time) (on under)
    some (⟨ev.cut,ev.knownThrough⟩,[r])
  | _ => none

def loanPair (ev : Input) : Outcomes :=
  match entry ev with
  | none => []
  | some (v,rs) =>
    let p := Ledger.pair
    match Ledger.assess p v rs, Ledger.posted p v rs with
    | .ok s,.ok n =>
      if s.collectible == n then one [s.room,s.openTotal,n,s.unsecured] else []
    | _,_ => []

/-- В соседнем деле об оформлении общего поручительства даны два
уже созревших долга и отсутствие платежей. Точные сроки в него
не добавляются. Проверка формы предшествует проверке размера. -/
def duePair (p : Ledger.TermsFile) (v : Ledger.View) (xs : List Ledger.Payment) :
    Ledger.Statement :=
  let rs := Ledger.journal v xs
  let left := fun id amount =>
    amount - Surety.received rs v.cut.day (fun r => r.debt == id)
  ⟨p,v,left p.first p.firstFace,left p.second p.secondFace,
    (p.terms.remainingLimit v.cut.day rs).getD 0⟩

def form (ev : Input) : Outcomes :=
  match ev.history.2 with
  | [written,biz,limit] =>
    let p := {Ledger.pair with maxTotal := limit}
    let t := {p.terms with
      formation := if on written then .writtenOfferAccepted else .oralAgreement
      business := on biz
      totalPaymentLimit := if on limit then some limit else none}
    let v : Ledger.View := ⟨ev.cut,ev.knownThrough⟩
    match t.check with
    | .error _ => SuretyForm.checkAmount t [BookGuarantor.oldDebt,BookGuarantor.newDebt] ev.cut.day
    | .ok () =>
      let s := duePair p v []
      let a := {BookGuarantor.oldDebt with overduePrincipal := s.firstLeft}
      let b := {BookGuarantor.newDebt with overduePrincipal := s.secondLeft}
      match t.amount ev.cut.day [a,b] (Ledger.journal v []) with
      | .ok n => if n == s.collectible then one [1,n,0] else []
      | _ => []
  | _ => []

end Obligations.Audit.JointFive.Replay
