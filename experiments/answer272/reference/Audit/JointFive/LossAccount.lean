import Audit.JointFive.Loss
import Audit.Trial272.WorkLoss

namespace Obligations.Audit.JointFive.Replay
open Trial272

/-- Два самостоятельных объекта в данной записи по договору 1.
Основание идентификации — расход и доказанная торговая маржа за вычетом
издержек. При неизвестности объекта без разбивки вопрос останется открыт. -/
def commercial (ev : Input) : Outcomes :=
  let r := WorkLoss.lossRef
  let proof := WorkLoss.proved
  match ev.history.2 with
  | [income,repaired,paid,row] =>
    let f := WorkLoss.lossBook [
      ⟨7,atDay 4,proof,.actual (.established 60 (atDay 5))⟩,
      ⟨8,atDay 4,proof,.profit proof ⟨100,70,0,0⟩⟩]
    let doc := {f with
      infringerIncome := some ⟨atDay 4,proof,.established income (atDay 5)⟩
      receipts := [⟨r,10,9,atDay 5,atDay 5,.restored row,repaired⟩,
                   ⟨r,11,9,atDay 6,atDay 6,.paidDamages,paid⟩]}
    match doc.entries ev.cut ev.knownThrough with
    | .error .scope => one [0,0,0,0,2]
    | .error _ => []
    | .ok rs =>
      match doc.assessLoss rs ev.cut ev.knownThrough,
          doc.actionable (some ⟨r,.liable⟩) ev.cut ev.knownThrough with
      | .ok s,.ok true =>
        let view : Loss.Scope := ⟨r.duty,r.debtor,r.creditor,doc.market.currency⟩
        let a : Loss.Item := ⟨view,7,⟨some r.episode,some 1,none,none⟩,s.actual-s.restored⟩
        let b : Loss.Item := ⟨view,8,⟨some r.episode,some 2,none,none⟩,s.profit⟩
        (Loss.totals a b).map fun combined =>
          let amount := combined - s.furtherReduction404 - Damages.sumCredits rs .paidDamages
          let claim := Money.paymentDuty r.debtor r.creditor id amount
          [s.actual,s.profit,s.restored,amount,bit (claim.any fun d => d.debtor==4 && d.creditor==5)]
      | _,_ => []
  | _ => []

def symbol (s : String) : Nat :=
  s.data.foldl (fun a ch => a*1114113+ch.toNat+1) 0

/-- На фиксированной выписке обозначения взяты из одного договора.
Две независимые статьи заданы самими фактами примера со складом.
Адресацию записи и экономическое тождество можно изменять раздельно. -/
def replacement (previous : Option (Nat × Option Nat)) (unitPrice : Nat)
    (cut known : Surety.Moment) : Outcomes :=
  match Loss.priceDifference 2 unitPrice cut known with
  | none => []
  | some expense =>
    let ending := CoverDamageExamples.endWork
    let ref := ending.ref
    let view : Loss.Scope := ⟨symbol ref.duty,symbol ref.debtor,symbol ref.creditor,symbol "рубль"⟩
    let row := fun n obj qty =>
      Loss.Item.mk view n ⟨some (symbol ref.episode),obj,some (24,26),some 0⟩ qty
    let pending := row 3 (some 1) expense
    let amounts := match previous with
      | none => [expense]
      | some (i,obj) => Loss.totals (row i obj 600) pending
    if previous.any (fun p => p.1 == pending.row) then one [1,0,0] else
      amounts.map fun n =>
        let d := Money.paymentDuty ending.ref.debtor ending.ref.creditor id n
        [0,n,bit d.isSome]

def price (ev : Input) : Outcomes :=
  match ev.history.2 with
  | [article,unitPrice,previous] =>
    let record := if !on previous then none
      else if article == 1 then some (3,some 1) else some (77,some 2)
    replacement record unitPrice ev.cut ev.knownThrough
  | _ => []

theorem compare_references :
    replacement (some (77,some 1)) 1300 (atDay 26) (atDay 30) = [[0,600,1]] ∧
    replacement (some (77,some 2)) 1300 (atDay 26) (atDay 30) = [[0,1200,1]] ∧
    replacement (some (77,none)) 1300 (atDay 26) (atDay 30) = [[0,600,1],[0,1200,1]] ∧
    replacement (some (3,some 2)) 1000 (atDay 26) (atDay 30) = [[1,0,0]] := by
  refine ⟨?_,?_,?_,?_⟩ <;> rfl

end Obligations.Audit.JointFive.Replay
