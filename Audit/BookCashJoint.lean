import Audit.BookCashRun

namespace Obligations.Audit.BookCash
open Consistency Composition PaymentAllocation DesignatedPayment BookWires BookRevaluation
open RecipientPayment ThirdPartyPayment
open Surety (Moment)
variable {K P I B L Q R : Type} {s : Sales K P I} [DecidableEq K] [DecidableEq B] [DecidableEq P]
variable (g : Dossier s B L) (p : Cash s Q R)
open BookRevaluation (Position)
open WireBook WireConsistency
variable (a z : Position) (days : Series)

def ordered : Nat → List Row → Bool
  | _, [] => true
  | d, x::xs => decide (d ≤ x.day) && ordered x.day xs

def inputs :=
  before g p = .ok a ∧ insert g p a = .ok z ∧ journal g p z = .ok days ∧
  p.handover.cash.day ≤ g.horizon.cut.day ∧ g.first.day ≤ stamp g p ∧
  ordered 0 (BookWires.collect g.wires g.horizon.cut.day g.wires.rows) = true ∧
  (g.wires.rows.map Entry.id).contains p.receiptId = false ∧
  g.interest.file.receipts.any (fun x => x.id == p.receiptId) = false ∧
  conditions g days

abbrev Result (K P I : Type) := Answer K P × ThirdPartyClaims.Outcome P I

inductive Topic where
  | ledger | third | rights
  | civil (t : Rule) (other : t ≠ .bank)

def law (x : Result K P I) : Topic → Prop
  | .ledger => entry g p a z ∧ sequence g p z days
  | .third => Witness ThirdPartyClaims.model (assessment g p a) x.2
  | .rights => reconciled g p a z x.2 ∧ title g p a z x.2
  | .civil t _ => rule g days x.1 t

def model : Model Unit BookReadings.Profile Topic Topic (Result K P I → Prop) (Result K P I) where
  admissible b := b = date g ∧ inputs g p a z days
  possible _ _ := journal g p z = .ok days
  derives _ n topic f := n = topic ∧ f = fun x => law g p a z days x n
  satisfies x _ f := f x
  gap _ t := match t with
    | .civil .sanction _ | .civil .limit _ => BookSanctions.gap (docket g days) .court
    | .ledger => ∃ i day, day ≤ g.horizon.cut.day ∧
        BookCurrency.rate g.profile (terms (g.fx i) day) = none
    | .third => ∃ o, Witness ThirdPartyClaims.model (assessment g p a) o ∧
        ThirdPartyClaims.checkedFlag (history g p a) o = none
    | _ => False

theorem laws (x : Result K P I) (v : Witness (model g p a z days) (date g) x) :
    ∀ t, law g p a z days x t := fun t => v.2 t t _ ⟨rfl,rfl⟩

theorem extend (ok : inputs g p a z days) (choice : Option Nat) :
    (∃ x, Witness (model g p a z days) (date g) x ∧ x.1.sanctions.choice = choice) ↔
      BookSanctions.allowed (docket g days) choice := by
  constructor
  · rintro ⟨x,v,rfl⟩
    exact (laws g p a z days x v (.civil .sanction (by intro h; cases h))).1.1
  · intro legal
    obtain ⟨pre,e,read,offered,_,_,_,_,valid⟩ := ok
    obtain ⟨x,pick,all⟩ := complete_rules g days valid choice legal
    obtain ⟨o,w⟩ := ThirdPartyClaims.jointly_realizable _ (admissible g p a offered)
    have posted := entry_ok g p a z pre e
    have link := reconcile g p a z o offered posted.2.1 w
    refine ⟨(x,o),⟨read,?_⟩,pick⟩
    rintro n _ _ ⟨rfl,rfl⟩
    cases n with
    | ledger => exact ⟨posted,(sequence_exact ..).mp read⟩
    | third => exact w
    | rights => exact ⟨link,BookCash.split g p a z o w link⟩
    | civil t ne => exact all t ne

theorem joint : JointlyRealizable (model g p a z days) := by
  rintro b ⟨rfl,ok⟩
  have valid : conditions g days := ok.2.2.2.2.2.2.2.2
  obtain ⟨choice,legal⟩ := BookSanctions.exists_choice (docket g days) valid.2.2.2.1
  obtain ⟨x,w,_⟩ := (extend g p a z days ok choice).mpr legal
  exact ⟨x,w⟩

end Obligations.Audit.BookCash
