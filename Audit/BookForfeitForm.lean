import Audit.BookForfeitTariff
namespace Obligations.Audit.BookForfeit
open Penalty CurrencyClause
variable {K P : Type}

open Security

inductive Form where
  | oral | document | exchange | notarized
  deriving DecidableEq

structure Agreement (K : Type) where
  mainForm : Form
  form : Form
  separate : Bool
  debtorConsents : Bool
  creditorConsents : Bool
  scope : List (K × Nat)
  validOtherwise : Bool
  tariff : Tariff

variable [DecidableEq K]

def clause (a : Agreement K) (id : K) (event : Nat) : Clause K where
  debtId := id
  form := match a.form with
    | .oral => .oral
    | .exchange => .exchangeEstablishingWrittenAgreement
    | _ => .signedDocument
  agreedForThisBreach := a.debtorConsents && a.creditorConsents && decide ((id,event) ∈ a.scope)
  otherwiseValid := a.validOtherwise
  tariff := a.tariff

def accepted (a : Agreement K) (id : K) (event : Nat) :=
  a.form ≠ .oral ∧ a.debtorConsents = true ∧ a.creditorConsents = true ∧
  (id,event) ∈ a.scope ∧ a.validOtherwise = true

theorem form_iff (a : Agreement K) (id : K) (event : Nat) :
    (clause a id event).instrument.recognizes id .contract = true ↔ accepted a id event := by
  cases h : a.form <;>
    simp [Instrument.recognizes,Clause.instrument,clause,accepted,h,and_assoc]

theorem independent (a : Agreement K) (id : K) (event : Nat) (main : Form) (sep : Bool) :
    clause {a with mainForm := main, separate := sep} id event = clause a id event := rfl

theorem unavailable (a : Agreement K) (id : K) (event : Nat) (h : ¬ accepted a id event)
    (law : Option Statutory) :
    select id .contract law (some (clause a id event)) = select id .contract law none := by
  rw [← form_iff] at h
  simp [select,Option.bind,h]

theorem agreed (a : Agreement K) (id : K) (event : Nat) (h : accepted a id event) :
    select id .contract none (some (clause a id event)) = .ok (some ⟨.contract,a.tariff⟩) := by
  rw [← form_iff] at h
  simp [select,Option.bind,h,pure,Except.pure]
  rfl

end Obligations.Audit.BookForfeit
