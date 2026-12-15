import Audit.BookSettledScope
namespace Obligations.Audit.BookFill
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party X : Type} {V : X → Type}
variable [DecidableEq Id] [DecidableEq Party]
  (p : ConsecutivePayments Id Party) (q : BookSanctions.Case Id Party)
  (terms : Terms) (xs : Lawsuits Id Party)
variable (b other : Nat) (c : BookPayments.Contract) (a : Nat)
  (out : PostedPayments Id Party) (cut : Moment) (day amount : Nat)
variable (x : Option Nat) (comparison : Nat)
variable (u : PerformerConsistency.History Id Party) (f : Moment → Responsibility.Facts Id)
  (closed : Option Moment)
variable (hearing : Surety.Hearing Id Party) (pool : Surety.Balances) (cash : Nat)
variable (onDay : Nat) (d : Surety.Distribution)
local notation "B" => receive out onDay d
variable (m : Resale Id Party)


def silent {i : Paragraph} (item : Item Id Party V i) : Item Id Party V i :=
  {item with src := {item.src with report := fun _ _ => none}}

variable (s : Supply Id Party (ivFields Id Party V) afterIV)
noncomputable def withoutResale : Supply Id Party (ivFields Id Party V) afterSale :=
  add financeRoot (financeItem p b m V) (add resaleRoot (silent (resaleItem p d m V))
    (add letterRoot (letterItem p m V) (add defenceRoot (defenceItem m cut V) s)))

theorem silent_ready (ok : ResaleOK p d m onDay cut) :
    allReady terms xs q.reading (withoutResale p b cut d m s) ↔ allReady terms xs q.reading s := by
  obtain ⟨v,w,y,z⟩ := iv_ready (V := V) p terms xs b d m onDay cut q.reading ok
  have blank : ready (silent (resaleItem p d m V)) terms xs q.reading :=
    ⟨w.1,fun _ _ _ _ _ => rfl⟩
  unfold withoutResale
  rw [add_ready financeRoot _ _ terms xs q.reading wantFinance (leader_root financeRoot),
    add_ready resaleRoot _ _ terms xs q.reading wantResale (leader_root resaleRoot),
    add_ready letterRoot _ _ terms xs q.reading wantLetter (leader_root letterRoot),
    add_ready defenceRoot _ _ terms xs q.reading wantDefence (leader_root defenceRoot),
    and_iff_right v,and_iff_right blank,and_iff_right y,and_iff_right z]


theorem silent_fit (ok : ResaleOK p d m onDay cut) (cap : b ≤ principal p)
    (o : Full (ivFields Id Party V))
    (credit : o (.inl .credit) = some (min p.suretyPayment.amount b))
    (fields : recordedIV o = ledgerIV p b d m cut)
    (fit : allFit terms xs q.reading s o) :
    allFit terms xs q.reading (withoutResale p b cut d m s) o := by
  unfold withoutResale
  rw [add_fits financeRoot _ _ terms xs q.reading wantFinance (leader_root financeRoot),
    add_fits resaleRoot _ _ terms xs q.reading wantResale (leader_root resaleRoot),
    add_fits letterRoot _ _ terms xs q.reading wantLetter (leader_root letterRoot),
    add_fits defenceRoot _ _ terms xs q.reading wantDefence (leader_root defenceRoot)]
  refine ⟨⟨_,(finance_exact p b m ok.cash cap _).mpr rfl,?_⟩,
    ⟨_,(assignment_exact p d m onDay cut ok _).mpr rfl,?_⟩,
    ⟨_,(letter_exact p m _).mpr rfl,?_⟩,⟨_,(defence_exact m cut _).mpr rfl,?_⟩,fit⟩
  · exact (line_exact o .payment (fundedValue p b) (some (some (min p.suretyPayment.amount b))) none).mpr
      ⟨congrFun fields .payment,fun _ e => credit.trans (Option.some.inj e),fun _ e => by cases e⟩
  · intro k v hit
    change none = some v at hit
    contradiction
  · exact (line_exact o .advice (notifiedValue p m) none none).mpr
      ⟨congrFun fields .advice,(fun _ e => by cases e),fun _ e => by cases e⟩
  exact (line_exact o .defence (defenceValue m cut) none none).mpr
    ⟨congrFun fields .defence,(fun _ e => by cases e),fun _ e => by cases e⟩

end Obligations.Audit.BookFill
