import Audit.BookNotice
namespace Obligations.Audit.BookFill.Documents
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Party : Type}
variable [DecidableEq Party]
  (p : ConsecutivePayments String Party) (q : BookSanctions.Case String Party)
  (terms : Terms) (xs : Lawsuits String Party)
variable (b other : Nat) (c : BookPayments.Contract) (a : Nat)
  (out : PostedPayments String Party) (cut : Moment) (day amount : Nat)
variable (x : Option Nat) (comparison : Nat)
variable (u : PerformerConsistency.History String Party) (f : Moment → Responsibility.Facts String)
  (closed : Option Moment)
variable (hearing : Surety.Hearing String Party) (pool : Surety.Balances) (cash : Nat)
variable (onDay : Nat) (d : Surety.Distribution)
local notation "B" => receive out onDay d
variable (m : Resale String Party)
variable (g : DealFacts String Party) (acct : Collection String Party d)
variable (bank : BookBankGap.Case) (gap : Option Int)
variable {K : Type} [DecidableEq K] (grp : Block K) (src : grp.Source)
variable (endFile : Finale Party) (last : LastGroup grp)
local notation "S" => closeRows endFile grp last
local notation "T" => Block.add grp src S


local notation "A" => withBank bank gap T
local notation "J" => withTitle p d m onDay cut g acct A
local notation "Y" => plus p b other c (withCharges p q (withOffset q x comparison (withActor q u f closed (withBond p hearing B pool cash (withIV p b cut d m J)))))
local notation "D" => rest terms Y
local notation "R" => refsAt (location p cut day D)
local notation "W" => whole p B a b other cut day amount D
set_option maxHeartbeats 1500000
open IndependentGuarantee.BeneficiaryLiability (Shares)
open Identity (planOf runAt triple menu picks feasible Picks)
local notation "V" => Block.extend grp (FinalValue endFile)
local notation "BV" => bankFields String Party V
variable (before : due p p.opening = .ok a) (after : due p (first p) = .ok b)
  (ord : b ≤ a) (sale : Realized p q terms out cut day amount pool cash onDay d)
  (good : works (refsAt (location p cut day (rest terms (plus p b other c (withCharges p q (withOffset q x comparison (withActor q u f closed (withBond p hearing (receive out onDay d) pool cash (withIV p b cut d m (withTitle p d m onDay cut g acct (withBank bank gap (Block.add grp src (closeRows endFile grp last))))))))))))) (BookColumns.plan (refsAt (location p cut day (rest terms (plus p b other c (withCharges p q (withOffset q x comparison (withActor q u f closed (withBond p hearing (receive out onDay d) pool cash (withIV p b cut d m (withTitle p d m onDay cut g acct (withBank bank gap (Block.add grp src (closeRows endFile grp last))))))))))))) (whole p (receive out onDay d) a b other cut day amount (rest terms (plus p b other c (withCharges p q (withOffset q x comparison (withActor q u f closed (withBond p hearing (receive out onDay d) pool cash (withIV p b cut d m (withTitle p d m onDay cut g acct (withBank bank gap (Block.add grp src (closeRows endFile grp last))))))))))))) (histories cut day) q.reading)
local notation "F" => BookColumns.book R W
local notation "M" => registry R (BookColumns.plan R W) (domain (histories cut day) q.reading)
local notation "H" => assess (stamp cut day []) q.reading

variable (run : p.post = .ok out)
local notation "File" => make p q terms b other a out cut day amount onDay d Y run before after ord (Realized.dueNow sale)
  (all_static p q b other c out cut x comparison u f closed hearing pool cash onDay d m g acct bank gap grp src endFile last) good

private theorem skipAdded {Id Party X : Type} {VV : X → Type} {need : Paragraph → Prop}
    (k : Paragraph) (i : Item Id Party VV k) (s : Supply Id Party VV (exceptFor need k))
    (q : Paragraph) (h : need q) (e : q ≠ k) : add k i s q h = s q ⟨h,e⟩ := by
  simp only [add,dif_neg e]


theorem transfer_source : Identity.query File [] resaleRoot =
    ⟨resaleRoot,⟨String,Party,Unit,inferInstance,inferInstance,inferInstance,PUnit.unit⟩,assigned p d m⟩ := by
  have one : installed p B a b other cut day amount terms Y resaleRoot =
      resaleItem p d m (titleType String Party (bankType V)) := by
    refine (lookup p B a b other cut day amount terms Y resaleRoot (by rfl)).trans ?_
    have h := wantResale
    unfold plus withCharges withOffset withActor withBond withIV
    refine Eq.trans (skipAdded _ _ _ _ _ h.1.1.1.1.1.1.1.1.1.1.2) ?_
    refine Eq.trans (skipAdded _ _ _ _ _ h.1.1.1.1.1.1.1.1.1.2) ?_
    refine Eq.trans (skipAdded _ _ _ _ _ h.1.1.1.1.1.1.1.1.2) ?_
    refine Eq.trans (skipAdded _ _ _ _ _ h.1.1.1.1.1.1.1.2) ?_
    refine Eq.trans (skipAdded _ _ _ _ _ h.1.1.1.1.1.1.2) ?_
    refine Eq.trans (skipAdded _ _ _ _ _ h.1.1.1.1.1.2) ?_
    refine Eq.trans (skipAdded _ _ _ _ _ h.1.1.1.1.2) ?_
    refine Eq.trans (skipAdded _ _ _ _ _ h.1.1.1.2) ?_
    refine Eq.trans (skipAdded _ _ _ _ _ h.1.1.2) ?_
    refine Eq.trans (skipAdded _ _ _ _ _ h.1.2) ?_
    refine Eq.trans (skipAdded _ _ _ _ _ h.2) ?_
    simp [add]
  exact congrArg (fun t => (⟨resaleRoot,t.src.args,input t terms [] q.reading⟩ : Identity.Question)) one

end Obligations.Audit.BookFill.Documents
