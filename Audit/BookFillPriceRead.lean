import Audit.BookFillPrice
namespace Obligations.Audit.BookFill
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings
open Surety (Moment)
open BookDeposit
variable {Party : Type} [DecidableEq Party]
variable (l : BookBank.Ledger Party) (sale : BookDeposit.Ledger Party) (side : Bool) (damage : Nat)
local notation "F" => priceBlock Party
local notation "U" => priceSource sale side damage
local notation "Z" => BookDeposit.totals sale
variable (t : BookReadings.Terms) (r : Profile)

theorem aggregate_amounts (bound : sale.plan.paid ≤ sale.price) :
    amounts sale.contract (aggregate sale) = some Z := by
  obtain ⟨_,inv⟩ := advance sale _ 5 0 (requested sale.plan.instructions 0) (initial sale bound)
  rw [Nat.zero_add] at inv
  change invariant sale (aggregate sale) _ at inv
  obtain ⟨used,held,d,read,_,_,_,price,full⟩ := inv
  change (aggregate sale).fund.used = spent sale at used
  simp only [amounts,read,Option.map,BookDeposit.totals,Option.some.injEq,Totals.mk.injEq]
  omega

theorem price_valid (link : linkedPrice l sale) : (F).valid t r U := by
  have settled := (verify_exact ..).mp link.2.2.2.2.1
  intro i
  cases i
  · change (snapshot sale).before (snapshot sale) = false
    simp [Moment.before]
  · have clock : (stamp sale 2).before (stamp sale 1) = false := by simp [stamp,Moment.before]; omega
    refine ⟨clock,settled.1.1,rfl,[clause sale],?_,?_⟩
    · have self : (stamp sale 1).before (stamp sale 1) = false := by simp [Moment.before]
      change (BookDeposit.file sale).book (stamp sale 1) = .ok [clause sale]
      simp [EarnestMoney.File.book,BookDeposit.file,clause,self,bind,Except.bind,pure,Except.pure,forIn,List.forIn,List.forIn.loop]
    change ((BookDeposit.file sale).issued [clause sale]).foldl (fun n row => n + row.amount) 0 = sale.plan.paid
    by_cases h : 0 < sale.plan.paid
    · simp [EarnestMoney.File.issued,BookDeposit.file,clause,h]
    have zero : sale.plan.paid = 0 := by omega
    simp [EarnestMoney.File.issued,BookDeposit.file,clause,zero]
  refine ⟨?_,rfl,Nat.zero_le _⟩
  change (opening sale).debts.lookup sale.contract = some (account sale)
  simp [opening,List.lookup]

def priceAnswers (base : (F).answer .backing) : (F).values
  | .backing => base
  | .earnest => (qualification sale,failure sale side damage)
  | .fund => aggregate sale

theorem price_reading (link : linkedPrice l sale) :
    ∃ base : (F).answer .backing,
      (F).solved t r U (priceAnswers sale side damage base) ∧
      base.1.principal.balance = l.balance ∧ base.1.principal.due = l.balance ∧
      base.1.principal.id = l.debt ∧ base.1.principal.debtor = l.principal ∧
      base.1.principal.creditor = l.beneficiary ∧ base.1.backing () = .independentTerms := by
  have ok := price_valid l sale side damage t r link
  have settled := (verify_exact ..).mp link.2.2.2.2.1
  let a : Assessment (SecurityConsistency.History String Party Unit) Unit :=
    ⟨briefing sale,snapshot sale,snapshot sale,()⟩
  obtain ⟨base,w⟩ := SecurityConsistency.security_realizable a (ok .backing)
  have balance := w.1.2.2.2.2.1
  have due := w.1.2.2.2.2.2.1.2
  have total : sale.plan.paid + (Z).used + l.balance = sale.price := by
    rw [← link.2.2.2.2.2]
    exact (summary sale settled.1.2.1).2.2.1
  have sub : sale.price - (sale.plan.paid + (Z).used) = l.balance := by omega
  simp [a,briefing,Security.totalBy,sub] at balance
  simp [a,briefing,Security.totalBy,sub,balance] at due
  refine ⟨base,?_,balance,due,w.1.2.1.trans link.1,w.1.2.2.1.trans link.2.1,
    w.1.2.2.2.1.trans link.2.2.1,?_⟩
  · intro i
    cases i
    · exact w
    · exact settled.2.1.2 side damage
    let f : Assessment (SecurityFundConsistency.Entry String Party) Unit :=
      ⟨aggregateFund sale,snapshot sale,snapshot sale,()⟩
    obtain ⟨v,h⟩ := SecurityFundConsistency.credit_realizable f (ok .fund)
    have eq : aggregate sale = v := h.2 () () (.posted _) rfl
    subst v
    exact h
  have read : (a.history.instrument ()).backing
      (Security.loanPosition a.history.loan .binding {} a.cut.day) = base.1.backing () :=
    w.2 () () (.backing _) rfl
  rw [← read]
  simp [a,briefing,Security.Instrument.backing,Security.Instrument.recognizes,
    Security.loanPosition,Security.Installments.position,Security.Installments.positionAfterReturns]

end Obligations.Audit.BookFill
