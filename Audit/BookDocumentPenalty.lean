import Audit.BookDocumentChange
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

private theorem penaltyColumn {X : Type} {VV : X → Type}
    (tailRows : Supply String Party (fields String Party (resultKind VV)) afterOffset)
    (other : Nat) (x : Option Nat) (comparison : Nat) (p : ConsecutivePayments String Party)
    (q : BookSanctions.Case String Party) (b : Nat) (contract : BookPayments.Contract) :
    let rows := plus p b other contract (withCharges p q (withOffset q x comparison tailRows))
    rows relief wantReview.1.1.1 = reviewItem p q (resultKind VV) ∧
    rows offsetRoot wantOffset.1.1.1.1.1 = offsetItem q x comparison VV := by
  dsimp only
  constructor
  · simp only [plus,withCharges,add,dif_neg wantReview.1.1.2,dif_neg wantReview.1.2,dif_neg wantReview.2,dif_pos rfl,dif_pos True.intro]
  simp only [plus,withCharges,withOffset,add,dif_neg wantOffset.1.1.1.1.2,dif_neg wantOffset.1.1.1.2,
    dif_neg wantOffset.1.1.2,dif_neg wantOffset.1.2,dif_neg wantOffset.2,dif_pos rfl,dif_pos True.intro]


theorem read_penalty (y : (planOf File).Result) (w : runAt File [] y) : triple File y .penalty = some x := by
  have pair := penaltyColumn (withActor q u f closed (withBond p hearing B pool cash (withIV p b cut d m J)))
    other x comparison p q b c
  obtain ⟨v,eq,hit⟩ := Identity.reported File [] y w.1 relief
  obtain ⟨z,_,post⟩ := Identity.reported File [] y w.1 offsetRoot
  let value : Option Nat := v
  let payment : Nat × Nat := z
  have one : y.1 (.inr (some (.inl true))) = value := hit _ _ (by
    change (installed p B a b other cut day amount
      terms Y relief).src.report value (.inr (some (.inl true))) = some value
    rw [lookup _ _ _ _ _ _ _ _ _ _ _ (show missing relief from by rfl)]
    exact congrArg (fun t => t.src.report value (.inr (some (.inl true)))) pair.1)
  have two : y.1 (.inr (some (.inl true))) = x := post _ _ (by
    change (installed p B a b other cut day amount
      terms Y offsetRoot).src.report payment (.inr (some (.inl true))) = some (x)
    rw [lookup _ _ _ _ _ _ _ _ _ _ _ (show missing offsetRoot from by rfl)]
    exact congrArg (fun t => t.src.report payment (.inr (some (.inl true)))) pair.2)
  exact eq.trans (congrArg some (one.symm.trans two))


end Obligations.Audit.BookFill.Documents
