import Audit.BookRevaluationReceipt

namespace Obligations.Audit.BookRevaluation
open Consistency Composition PaymentAllocation PaymentComponents DesignatedPayment WireConsistency
open BookWires BookPayments BookReadings WireBook
open Surety (Moment)
variable {K P I B L : Type} {s : Sales K P I} [DecidableEq K] [DecidableEq B]
  (w : Book s B L)
open CurrencyPayment
variable (r : Profile)
variable (f : Side → Clause)
variable [DecidableEq P] (c : BookPayments.Contract) (episode : K)

inductive Issue (K : Type) where
  | gap (id : K)
  | order (id : K) (day previous : Nat)
  | quote (day : Nat) (why : CurrencyClause.Issue)
  | duplicate
  deriving DecidableEq

def classify (cut previous : Nat) (x : Entry K B L) : Except (Issue K) (Option Nat) :=
  match legalDay x.wire (reading r) with
  | none => .error (.gap x.id)
  | some none => .ok none
  | some (some day) =>
    if cut < day then .ok none
    else if day < previous then .error (.order x.id day previous)
    else .ok (some day)

theorem dated {cut previous day : Nat} {x : Entry K B L}
    (e : classify r cut previous x = .ok (some day)) :
    legalDay x.wire (reading r) = some (some day) ∧ previous ≤ day ∧ day ≤ cut := by
  unfold classify at e
  repeat' split at e
  all_goals cases e
  exact ⟨by assumption,by omega,by omega⟩

def mark (day : Nat) (a : Position) : Except (Issue K) Position :=
  (reprice r f a day).mapError (.quote day)

def run (cut : Nat) : Nat → Position → List (Entry K B L) → Except (Issue K) Position
  | _,a,[] => mark r f cut a
  | previous,a,x::xs =>
    match classify r cut previous x with
    | .error e => .error e
    | .ok none => run cut previous a xs
    | .ok (some day) =>
      (mark r f day a).bind fun before =>
        ((book w r f before (row x day)).mapError (.quote day)).bind fun next =>
          run cut day next xs

def snapshotAt (cut : Nat) :=
  if once (w.rows.map Entry.id) then run w r f cut 0 (opening w f) w.rows
  else .error .duplicate

def currencies (a : Position) (day : Nat) :=
  ∀ i, Witness CurrencyConsistency.model
    (BookCurrency.assessAt (s := s) r (terms (f i) day) i day (a.units i))
    (s.buyer,s.seller,⟨BookCurrency.rate r (terms (f i) day),.ok (a.debts i).principal⟩)

def move (a : Position) (x : Entry K B L) (day : Nat) (z : Position) :=
  ∃ b, reprice r f a day = .ok b ∧ currencies (s := s) r f b day ∧
    book w r f b (row x day) = .ok z ∧ settled w r f b (row x day) z ∧
    currencies (s := s) r f z day ∧ agrees w r b x day z ∧
    recorded w r c episode b (row x day) z

def trace (cut : Nat) : Nat → Position → List (Entry K B L) → Position → Prop
  | _,a,[],last => reprice r f a cut = .ok last ∧ currencies (s := s) r f last cut
  | previous,a,x::xs,last =>
    (classify r cut previous x = .ok none ∧ trace cut previous a xs last) ∨
    ∃ day z, classify r cut previous x = .ok (some day) ∧
      move w r f c episode a x day z ∧ trace cut day z xs last

theorem statements {a : Position} {day : Nat} (ok : marked r f a day) :
    currencies (s := s) r f a day := fun i => (currency ..).mp (ok i)

theorem movement {a b z : Position} {day : Nat} {x : Entry K B L}
    (date : legalDay x.wire (reading r) = some (some day))
    (price : reprice r f a day = .ok b) (posted : book w r f b (row x day) = .ok z) :
    move w r f c episode a x day z := by
  have before := (repriced r f price).1
  obtain ⟨next,e,ok⟩ := post w r f b (row x day) before
  cases Except.ok.inj (e.symm.trans posted)
  exact ⟨b,price,statements r f before,e,ok,statements r f ok.1,
    bank_step w r f _ _ _ _ date ok,receipt w r f c episode _ _ _ ok⟩

end Obligations.Audit.BookRevaluation
