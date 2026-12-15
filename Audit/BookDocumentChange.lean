import Audit.BookDocumentRows
import Audit.BookDocumentCase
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

local notation "F" => BookColumns.book R W
local notation "M" => registry R (BookColumns.plan R W) (domain (histories cut day) q.reading)
local notation "H" => assess (stamp cut day []) q.reading

theorem bank_projection (o : Full BV) (h : common R F H o) :
    BookBankGap.possible bank gap q.reading (bankAt o) := by
  have acc := (BookColumns.joint R W (stamp cut day []) q.reading o).mp h
  have more := ((whole_exact p B a b other cut day amount D [] q.reading o).mp acc).2
  have fits := (fits_iff p B a b other cut day amount terms [] q.reading Y o).mp more
  apply (bank_group_fit terms [] q.reading bank gap o).mp
  intro i
  have need : missing (bankRoot i) := by cases i <;> rfl
  rw [← at_bank p q b other c out cut x comparison u f closed hearing pool cash onDay d m g acct bank gap grp src endFile last i need]
  exact fits _ need (bankPrimary i)

theorem exchange (o : Full BV) (h : common R F H o) (y : BookBankGap.Field → Int)
    (allowed : BookBankGap.possible bank gap q.reading y) :
    common R F H (update o y) := by
  have acc := (BookColumns.joint R W (stamp cut day []) q.reading o).mp h
  obtain ⟨core,more⟩ := (whole_exact p B a b other cut day amount D [] q.reading o).mp acc
  have fits := (fits_iff p B a b other cut day amount terms [] q.reading Y o).mp more
  apply (BookColumns.joint R W (stamp cut day []) q.reading _).mpr
  apply (whole_exact p B a b other cut day amount D [] q.reading _).mpr
  refine ⟨core,(fits_iff p B a b other cut day amount terms [] q.reading Y _).mpr ?_⟩
  intro j hj root
  by_cases hit : ∃ i, bankRoot i = j
  · obtain ⟨i,rfl⟩ := hit
    rw [at_bank p q b other c out cut x comparison u f closed hearing pool cash onDay d m g acct bank gap grp src endFile last i hj]
    exact (bank_group_fit terms [] q.reading bank gap (update o y)).mpr allowed i
  exact unchanged _ (isolated p q b other c out cut x comparison u f closed hearing pool cash onDay d m g acct bank gap grp src endFile last j hj) hit _ _ _ _ y (fits _ hj root)

end Obligations.Audit.BookFill.Documents
