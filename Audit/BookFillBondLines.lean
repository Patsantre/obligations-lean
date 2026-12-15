import Audit.BookFillBond
namespace Obligations.Audit.BookFill
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party X : Type} {V : X → Type}
variable [DecidableEq Id] [DecidableEq Party]
  (p : ConsecutivePayments Id Party) (q : BookSanctions.Case Id Party)
  (terms : Terms) (xs : Lawsuits Id Party)

open SuretyConsistency
variable (hearing : Surety.Hearing Id Party) (out : PostedPayments Id Party)
  (pool : Surety.Balances) (cash : Nat) (r : Profile)
variable (b other : Nat) (c : BookPayments.Contract) (a n : Nat)

def saleKind (V : X → Type) : Option X → Type
  | none => Option Surety.Distribution
  | some k => V k

abbrev saleFields (Id Party : Type) (V : X → Type) := accountFields Id Party (saleKind V)
abbrev saleReport (Id Party : Type) (V : X → Type) := Report Id Party (chain Id Party (saleKind V))

def bondLine (V : X → Type) (y : Outcome Party) : saleReport Id Party V
  | .inl .credit => some ((collectible p y.result).toOption.map (min p.suretyPayment.amount))
  | .inl .closing => some ((collectible p y.result).toOption.map (fun d => d - min p.suretyPayment.amount d))
  | _ => none

def bondItem (V : X → Type) : Item Id Party (saleFields Id Party V) bondRoot :=
  ⟨whenPaid p,whenPaid p,⟨Id,Party,inferInstance,inferInstance,PUnit.unit⟩,
    fun _ => (bondAt p hearing).history,bondLine p V⟩

def bookBalance := out.file.balances p.suretyPayment.day

def saleLine (V : X → Type) (y : Option Surety.Distribution) : saleReport Id Party V
  | .inl .credit => some (if (bookBalance p out).toOption = some pool then
      out.file.journal.getLast?.map (·.amount) else none)
  | .inr (some (.inr (some (some (some none))))) => some y
  | _ => none

def saleItem (V : X → Type) : Item Id Party (saleFields Id Party V) saleRoot :=
  ⟨whenPaid p,whenPaid p,PUnit.unit,fun _ => ⟨pool,cash,p.suretyPayment.day⟩,saleLine p out pool V⟩

theorem bond_clock : SuretyConsistency.model.admissible (bondAt p hearing) := by
  change (whenPaid p).before (whenPaid p) = false
  simp [whenPaid,Surety.Moment.before]

theorem bond_ready :
    ready (bondItem p hearing V) terms xs r ∧ ready (saleItem p out pool cash V) terms xs r := by
  refine ⟨⟨bond_clock p hearing,?_⟩,⟨sale_valid p terms pool cash r,?_⟩⟩
  all_goals intro u v _ _ eq; change u = v at eq; rw [eq]

variable (tail : (k : Bool ⊕ Option (Option (Option (Option X)))) →
  types Id Party (chain Id Party (saleKind V)) k)
local notation "O" => fullRecord p b other c a n tail

theorem bond_fit :
    fits (bondItem p hearing V) terms xs r O ↔ heard p hearing = .ok b := by
  constructor
  · rintro ⟨y,h,g⟩
    have e : some (min p.suretyPayment.amount b) =
        (collectible p y.result).toOption.map (min p.suretyPayment.amount) := g (.inl .credit) _ rfl
    have j : some (b - min p.suretyPayment.amount b) =
        (collectible p y.result).toOption.map (fun d => d - min p.suretyPayment.amount d) :=
      g (.inl .closing) _ rfl
    rw [bond_result p hearing h] at e j
    cases t : heard p hearing <;> simp [t,Except.toOption] at e j
    congr 1
    omega
  intro eq
  obtain ⟨y,h⟩ := surety_realizable _ (bond_clock p hearing)
  have e := (bond_result p hearing h).trans eq
  refine ⟨y,h,?_⟩
  change ParagraphFields.extendsReport O (bondLine p V y)
  rintro ((_ | _ | _ | _ | _ | _) | k) v hit
  all_goals simp [bondLine,e,Except.toOption] at hit
  all_goals first | contradiction | subst v; rfl

end Obligations.Audit.BookFill
