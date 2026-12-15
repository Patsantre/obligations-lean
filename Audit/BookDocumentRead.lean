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

theorem read_bank (y : (planOf File).Result) (w : runAt File [] y) :
    ∃ (s : Shares) (v : Nat × Nat), triple File y .distribution = some s ∧
      triple File y .liability = some v ∧ bankAt y.1 = BookBankGap.sheet s v := by
  obtain ⟨s,es,hs⟩ := Identity.reported File [] y w.1 bank20
  obtain ⟨v,ev,hv⟩ := Identity.reported File [] y w.1 bank22
  let share : Shares := s
  let fee : Nat × Nat := v
  have one : installed p B a b other cut day amount terms Y bank20 = bankItem bank gap V false :=
    (lookup p B a b other cut day amount terms Y bank20 (by rfl)).trans
      (at_bank p q b other c out cut x comparison u f closed hearing pool cash onDay d m g acct bank gap grp src endFile last false (by rfl))
  have two : installed p B a b other cut day amount terms Y bank22 = bankItem bank gap V true :=
    (lookup p B a b other cut day amount terms Y bank22 (by rfl)).trans
      (at_bank p q b other c out cut x comparison u f closed hearing pool cash onDay d m g acct bank gap grp src endFile last true (by rfl))
  change ParagraphFields.extendsReport y.1 ((installed p B a b other cut day amount terms Y bank20).src.report share) at hs
  change ParagraphFields.extendsReport y.1 ((installed p B a b other cut day amount terms Y bank22).src.report fee) at hv
  rw [one] at hs
  rw [two] at hv
  have left := (bank_line y.1 (BookBankGap.allocation share)).mp hs
  have right := (bank_line y.1 (BookBankGap.liability gap fee)).mp hv
  refine ⟨share,fee,es,ev,?_⟩
  funext k
  cases k
  · exact left .bank _ rfl
  · exact left .principal _ rfl
  · exact left .surety _ rfl
  · exact right .gross _ rfl
  exact right .balance _ rfl

end Obligations.Audit.BookFill.Documents
