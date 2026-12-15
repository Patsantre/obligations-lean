import Audit.BookBandsActive
import Audit.BookNamedBondPaper
namespace Obligations.Audit.BookNamedBond
open Surety BookFill BookFill.ChargeTests Consistency Composition
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

def file (p : Paper) : Assessment (SuretyConsistency.History String String) Unit :=
  let a := bondAt limited ordinary
  {a with history := {a.history with terms := terms p}}

def amount (p : Paper) :=
  let h := (file p).history
  h.terms.amount 2 h.debts h.receipts h.loss (some h.hearing)

def claim (p : Paper) :=
  let h := (file p).history
  h.terms.claim 2 h.debts h.receipts h.loss (some h.hearing)

theorem assessed (p : Paper) (y : SuretyConsistency.Outcome String)
    (h : Witness SuretyConsistency.model (file p) y) :
    y.result = amount p ∧ y.surety = p.signer ∧ y.creditor = p.creditor ∧
    claim p = y.result.map (Money.paymentDuty y.surety y.creditor id) :=
  ⟨(h.2 () (ordinary.debtorPosition,ordinary.contractualBan) (.amount (amount p)) rfl).symm,
    h.1.2.1,h.1.2.2.1,h.2 () (ordinary.debtorPosition,ordinary.contractualBan) (.claim (claim p)) rfl⟩

theorem issue (p : Paper) (why : Issue) (bad : (terms p).check = .error why) :
    amount p = .error why :=
  Terms.invalidAmount (terms p) _ _ _ _ _ _ bad

theorem late (p : Paper) (ok : linked p) (h : 2 < p.start) :
    amount p = .ok 0 := by
  have t : 2 < (terms p).effectiveFrom := h
  have off (ds : List (Debt String String)) (j : List (Receipt String))
      (loss : Option (String × Impairment)) (hearing : Option (Pleas String String)) (limit : Option Nat) :
      availableImpl% (terms p) 2 ds j loss hearing limit = .ok 0 := by
    conv => lhs; whnf
    simp [ok.1,t,bind,Except.bind,pure,Except.pure]
  change (terms p).amount 2 _ _ _ _ = _
  simp only [Terms.amount,off]
  rfl

theorem timing (p : Paper) (ok : linked p) :
    amount p = .ok (if p.start ≤ 2 then 1500 else 0) := by
  by_cases whenDue : p.start ≤ 2
  case neg => rw [if_neg whenDue,late p ok (by omega)]
  have e := ((matching p).mp ok).2
  rw [identity p ok]
  change amount (reference p.form p.start) = .ok (if p.start ≤ 2 then 1500 else 0)
  generalize p.start = n at *
  generalize p.form = f at *
  cases f <;> try contradiction
  all_goals try cases ‹Bool›
  all_goals try contradiction
  all_goals
    cases n with
    | zero => rfl
    | succ k =>
      cases k with
      | zero => rfl
      | succ m => cases m <;> first | omega | rfl

def usable (p : Paper) :=
  decide (p.debtor = "Д" ∧ p.creditor = "К" ∧ p.signer = "П" ∧
    p.debt = "поставка" ∧ p.start ≤ 2) && established p.form

theorem usableExact (p : Paper) :
    usable p = true ↔ linked p ∧ amount p = .ok 1500 := by
  have h : usable p = true ↔ linked p ∧ p.start ≤ 2 := by
    simp only [usable,Bool.and_eq_true,decide_eq_true_eq,matching,aligned]
    exact ⟨fun ⟨⟨a,b,c,d,t⟩,f⟩ => ⟨⟨⟨a,b,c,d⟩,f⟩,t⟩,
      fun ⟨⟨⟨a,b,c,d⟩,f⟩,t⟩ => ⟨⟨a,b,c,d,t⟩,f⟩⟩
  rw [h]
  apply and_congr_right
  intro ok
  rw [timing p ok]
  split <;> simp_all

theorem funded (p : Paper) (h : usable p = true) :
    claim p = .ok (some ⟨"П","К",.perform 1500⟩) := by
  obtain ⟨ok,eq⟩ := (usableExact p).mp h
  obtain ⟨_,c,s,_⟩ := ((matching p).mp ok).1
  change (amount p >>= fun n => Except.ok (Money.paymentDuty p.signer p.creditor id n)) = _
  rw [eq,c,s]
  rfl

end Obligations.Audit.BookNamedBond
