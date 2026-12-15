import Audit.BookEarlySaleTests
namespace Obligations.Audit.BookFill
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment SuretyConsistency
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party X : Type} {V : X → Type}
variable [DecidableEq Id] [DecidableEq Party]
  (p : ConsecutivePayments Id Party) (terms : Terms) (xs : Lawsuits Id Party)
  (hearing : Surety.Hearing Id Party) (pre : PostedPayments Id Party)
  (pool : Surety.Balances) (cash onDay : Nat) (r : Profile)

def datedLine (V : X → Type) (y : Option Surety.Distribution) : saleReport Id Party V
  | .inl .credit => some (if (pre.file.balances onDay).toOption = some pool then
      pre.file.journal.getLast?.map (·.amount) else none)
  | .inr (some (.inr (some (some (some none))))) => some y
  | _ => none

def datedItem (V : X → Type) : Item Id Party (saleFields Id Party V) saleRoot :=
  ⟨⟨onDay,0⟩,⟨onDay,0⟩,PUnit.unit,fun _ => ⟨pool,cash,onDay⟩,datedLine pre pool onDay V⟩

variable (s : Supply Id Party (saleFields Id Party V) afterSale)
noncomputable def datedBond : Supply Id Party (saleFields Id Party V) afterActor :=
  add bondRoot (bondItem p hearing V) (add saleRoot (datedItem pre pool cash onDay V) s)

theorem dated_ready (h : allReady terms xs r s) :
    allReady terms xs r (datedBond p hearing pre pool cash onDay s) := by
  unfold datedBond
  rw [add_ready bondRoot _ _ terms xs r wantBond (leader_root bondRoot),
    add_ready saleRoot _ _ terms xs r wantSale (leader_root saleRoot)]
  refine ⟨(bond_ready p terms xs hearing pre pool cash r).1,⟨?_,?_⟩,h⟩
  · exact ⟨by change (Moment.mk onDay 0).before ⟨onDay,0⟩ = false; simp [Surety.Moment.before],Nat.le_refl _⟩
  intro u v _ _ eq
  change u = v at eq
  rw [eq]

variable (b other : Nat) (c : BookPayments.Contract) (a n : Nat)
variable (tail : (k : Bool ⊕ Option (Option (Option (Option X)))) →
  types Id Party (chain Id Party (saleKind V)) k)
local notation "O" => fullRecord p b other c a n tail

theorem dated_fit (d : Surety.Distribution)
    (lastOK : matchesLast p pre b) (bond : heard p hearing = .ok b)
    (balance : pre.file.balances onDay = .ok pool)
    (paid : pool.distribute cash (choose r terms .priority) = .ok d)
    (amount : tail (.inr (some (some (some none)))) = some d)
    (fit : allFit terms xs r s O) :
    allFit terms xs r (datedBond p hearing pre pool cash onDay s) O := by
  unfold datedBond
  rw [add_fits bondRoot _ _ terms xs r wantBond (leader_root bondRoot),
    add_fits saleRoot _ _ terms xs r wantSale (leader_root saleRoot),bond_fit]
  let t : Assessment ProceedsHistory Surety.Priority :=
    ⟨⟨pool,cash,onDay⟩,⟨onDay,0⟩,⟨onDay,0⟩,choose r terms .priority⟩
  obtain ⟨y,w⟩ := proceeds_realizable t ⟨by simp [t,Surety.Moment.before],Nat.le_refl _⟩
  have yes : y = some d := w.2 () () (.posted d) paid
  subst y
  refine ⟨bond,⟨some d,w,?_⟩,fit⟩
  change ParagraphFields.extendsReport O (datedLine pre pool onDay V (some d))
  rintro ((_ | _ | _ | _ | _ | _) | (_ | (k | (_ | (_ | (_ | (_ | l))))))) v hit
  unfold matchesLast at lastOK
  all_goals simp [datedLine,balance,Except.toOption,lastOK] at hit
  all_goals first | contradiction | subst v; exact amount | subst v; rfl

end Obligations.Audit.BookFill
