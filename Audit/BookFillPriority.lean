import Audit.BookFillTitleVerdict
namespace Obligations.Audit.BookFill
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party X : Type} {V : X → Type}
variable [DecidableEq Id] [DecidableEq Party]
  (p : ConsecutivePayments Id Party) (q : BookSanctions.Case Id Party)
  (terms : Terms) (xs : Lawsuits Id Party)

variable (b : Nat) (d : Surety.Distribution)
variable (m : Resale Id Party) (onDay : Nat) (cut : Moment) (r : Profile)
open ClaimTransfer hiding Terms
variable (g : DealFacts Id Party) (acct : Collection Id Party d)
open Priority
variable (receipt : Id) (price otherPrice : Nat)

/-- Реконструкция двух продаж одной выделенной доли. Даты второго договора
и его исполнения здесь совпадают. Сведения о доставке писем не добавляются. -/
def portionRace : Race Id Party Unit :=
  let v := (stageAt p d m onDay cut g).history.right
  let c := {v.claim with quantity := (assignedValue d m).holderLeft}
  let right := {v with claim := c,arose := v.available,acquiredUnder := none}
  let history : Future.History Id Party Unit :=
    {register := {completeThrough := cut},
     payments := (titleFile p d m cut g).payments ++
       [⟨c.id,receipt,g.paidOn,.pay ⟨c.debtor,g.third.purchaser,(),g.toRival,false⟩⟩]}
  let sale := fun (id : Id) (buyer : Party) (agreed effective : Moment) (cost : Nat) =>
    let con : Bargain.Contract Id Party Unit :=
      {id,version := id,document := id,assignor := c.creditor,assignee := buyer,
       description := {selection := .each,contract := some c.id},
       basis := .sale () (.fixed cost),closing := .underContract (.notBefore effective)}
    let declarations := [Bargain.Declaration.mk id id id .contract c.creditor buyer agreed,
      ⟨id,id,id,.contract,buyer,c.creditor,agreed⟩]
    let book : Bargain.Book Id Party Unit :=
      {contract := con, facts := {completeThrough := cut,declarations},
       rights := [right], history := history,
       limits := fun _ => {terms := {contractualRestriction := g.ban},
                           covenant := if g.ban then .prohibition else .none}}
    book
  ⟨right,history,[sale m.deal m.buyer g.form.agreed m.effective price,
    sale g.rival g.third.purchaser g.third.acquired g.third.acquired otherPrice]⟩

end Obligations.Audit.BookFill
