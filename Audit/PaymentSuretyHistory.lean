import Audit.PaymentSuretyConsistency

namespace Obligations.Audit.PaymentSuretyHistory
open PaymentAllocation Surety Security PaymentSuretyConsistency

/-- Две уже зачисленные доли одного платежа должника в день проводки. -/
structure Posting where
  day : Nat
  shares : Amounts

private def Posting.receipts (p : Posting) (first second : K) : List (Receipt K) :=
  [⟨first,p.day,.principal,p.shares.first,none⟩,⟨second,p.day,.principal,p.shares.second,none⟩]

def withPostings (f : RecoveryFile K P) (other : Installments K P) :
    List Posting → RecoveryFile K P
  | [] => f
  | p :: ps => withPostings {f with journal := f.journal ++ p.receipts f.loan.id other.id} other ps

def credited (value : Posting → Nat) (cut : Nat) : List Posting → Nat
  | [] => 0
  | p :: ps => (if p.day ≤ cut then value p else 0) + credited value cut ps

private theorem credited_mono (x y : Posting → Nat) (le : ∀ p, x p ≤ y p)
    (cut : Nat) (ps : List Posting) : credited x cut ps ≤ credited y cut ps := by
  induction ps with
  | nil => exact Nat.le_refl _
  | cons p ps ih =>
    by_cases h : p.day ≤ cut <;> simp [credited,h] <;> first | exact ih | exact Nat.add_le_add (le p) ih

private def balances (f : RecoveryFile K P) (other : Installments K P) [DecidableEq K] (cut : Nat) :=
  (loanPosition (postedInstallments f.loan f.journal) f.status f.calendar cut,
    (postedInstallments other f.journal).position cut)

/-- Капитал и причитающаяся сумма обоих займов после всех проводок
учитывают именно доли, зачисленные к дню среза. -/
theorem positions_after_postings [DecidableEq K] (f : RecoveryFile K P) (other : Installments K P)
    (identified : other.id ≠ f.loan.id) (ps : List Posting) (cut : Nat) :
    let before := balances f other cut
    let afterP := balances (withPostings f other ps) other cut
    let x := credited (fun p => p.shares.first) cut ps
    let y := credited (fun p => p.shares.second) cut ps
    afterP.1.balance = before.1.balance - x ∧ afterP.1.due = before.1.due - x ∧
      afterP.2.balance = before.2.balance - y ∧ afterP.2.due = before.2.due - y := by
  induction ps generalizing f with
  | nil => simp [withPostings,credited]
  | cons p ps ih =>
    let next := {f with journal := f.journal ++ p.receipts f.loan.id other.id}
    have step := positions_after_rows f other identified p.day cut p.shares
    change (balances next other cut).1.balance = _ ∧ (balances next other cut).1.due = _ ∧
      (balances next other cut).2.balance = _ ∧ (balances next other cut).2.due = _ at step
    obtain ⟨hb,hd,hb',hd'⟩ := step
    obtain ⟨b,d,b',d'⟩ := ih next identified
    dsimp only [withPostings,credited]
    change (balances (withPostings next other ps) other cut).1.balance = _ ∧ _
    rw [b,d,b',d',hb,hd,hb',hd']
    simp [balances,Nat.sub_sub]

private theorem parts_sum [DecidableEq K] [DecidableEq P] (f : RecoveryFile K P)
    (cut : Nat) (parts : PrincipalParts) (policy : Imputation)
    (read : f.principalParts cut policy = .ok parts) :
    let balance := (loanPosition (postedInstallments f.loan f.journal) f.status f.calendar cut).balance
    parts.secured + parts.unsecured = balance := by
  unfold RecoveryFile.principalParts at read
  cases valid : f.terms.check with
  | error err => simp [valid,Except.mapError,bind,Except.bind] at read
  | ok u =>
    cases u
    cases selected : f.terms.selects f.loan.id f.loan.debtor f.loan.creditor <;>
      cases scope : f.terms.scope <;>
      simp [valid,selected,scope,Except.mapError,bind,Except.bind,pure,Except.pure,
        throw,MonadExceptOf.throw] at read
    cases read
    dsimp only
    split <;> cases f.terms.totalPaymentLimit <;> simp [Option.elim] <;> omega

/-- При соглашении об обеспеченной части свободный предел уменьшают
только доли первого займа, внесённые с даты начала поручительства по срез.
Общий остаток капитала учитывает также более ранние платежи. -/
theorem agreed_parts_after_postings [DecidableEq K] [DecidableEq P]
    (f : RecoveryFile K P) (other : Installments K P) (identified : other.id ≠ f.loan.id)
    (ps : List Posting) (cut : Nat) (p : PrincipalParts)
    (read : f.principalParts cut .securedFirstByAgreement = .ok p) :
    let balance := (balances f other cut).1.balance - credited (fun e => e.shares.first) cut ps
    let used := credited (fun e => if f.terms.effectiveFrom ≤ e.day then e.shares.first else 0) cut ps
    let secured := min balance (p.secured - used)
    (withPostings f other ps).principalParts cut .securedFirstByAgreement = .ok ⟨secured,balance-secured⟩ := by
  have invariant := parts_sum f cut p .securedFirstByAgreement read
  change p.secured + p.unsecured = (balances f other cut).1.balance at invariant
  induction ps generalizing f p with
  | nil =>
    cases p
    simp [credited,withPostings,read] at *
    constructor <;> omega
  | cons e es ih =>
    let next := {f with journal := f.journal ++ e.receipts f.loan.id other.id}
    let amount := if e.day ≤ cut then e.shares.first else 0
    let net := (balances f other cut).1.balance - amount
    let secured := if f.terms.effectiveFrom ≤ e.day then p.secured - amount else min p.secured net
    let q : PrincipalParts := ⟨secured,net-secured⟩
    have single : next.principalParts cut .securedFirstByAgreement = .ok q :=
      agreed_parts_after_rows f other identified e.day cut e.shares p read
    have cap : (balances next other cut).1.balance = net := (positions_after_rows f other identified e.day cut e.shares).1
    have eq := ih next identified q single
    change (withPostings next other es).principalParts cut .securedFirstByAgreement = _
    rw [eq]
    · dsimp only [credited]
      rw [cap]
      simp only [next,q,secured,net,amount]
      have bound := credited_mono (fun e => if f.terms.effectiveFrom ≤ e.day then e.shares.first else 0)
        (fun e => e.shares.first) (fun e => by dsimp only; split <;> omega) cut es
      by_cases active : f.terms.effectiveFrom ≤ e.day <;> by_cases visible : e.day ≤ cut <;>
        simp [active,visible,Nat.sub_sub] <;> omega
    · exact parts_sum next cut q _ single

private def loan (key amount : Nat) : Installments Nat String :=
  ⟨key,"компания","банк",1,amount,[⟨5,amount⟩],by simp,[]⟩

private def file : RecoveryFile Nat String where
  loan := loan 1 100
  terms := {
    id := 7, debtor := "компания", creditor := "банк", surety := "поручитель"
    formation := .writtenAgreement, scope := .specified 1, effectiveFrom := 7, totalPaymentLimit := some 50}

/-- Проводки до выдачи, в день выдачи и после неё, включая две строки
одного дня. Более поздние строки не влияют на ранние срезы. -/
theorem dated_postings_example :
    let other := loan 2 60
    let ps : List Posting := [⟨6,⟨20,5⟩⟩,⟨7,⟨15,0⟩⟩,⟨7,⟨10,0⟩⟩,⟨9,⟨15,10⟩⟩]
    let updated := withPostings file other ps
    let view := fun day => (updated.principalParts day .securedFirstByAgreement).map
      (fun p => ((balances updated other day).1.due,(balances updated other day).2.due,p.secured))
    view 6 = .ok (80,55,0) ∧ view 7 = .ok (55,55,25) ∧ view 8 = .ok (55,55,25) ∧
      view 9 = .ok (40,45,10) := by
  exact ⟨rfl,rfl,rfl,rfl⟩

end Obligations.Audit.PaymentSuretyHistory
