import Audit.BookDocumentRead
import Audit.BookDocumentPenalty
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

private theorem inject_sheet {s t : Shares} {v z : Nat × Nat}
    (eq : BookBankGap.sheet s v = BookBankGap.sheet t z) : s = t ∧ v = z := by
  have one := Int.ofNat.inj (congrFun eq .bank)
  have two := Int.ofNat.inj (congrFun eq .principal)
  have three := Int.ofNat.inj (congrFun eq .surety)
  have four := Int.ofNat.inj (congrFun eq .gross)
  have five := Int.ofNat.inj (congrFun eq .balance)
  cases s; cases t; cases v; cases z
  constructor <;> congr <;> assumption

theorem document_exact (choice : Picks) :
    choice ∈ menu File ↔ choice .penalty = x ∧
      BookBankGap.fits bank gap (choice .distribution) (choice .liability) := by
  rw [Identity.menu_exact]
  constructor
  · rintro ⟨y,w,hit⟩
    have penalty := read_penalty p q terms b other c a out cut day amount x comparison u f closed hearing pool cash onDay d m g acct bank gap grp src endFile last before after ord sale good run y w
    obtain ⟨s,v,hs,hv,eq⟩ := read_bank p q terms b other c a out cut day amount x comparison u f closed hearing pool cash onDay d m g acct bank gap grp src endFile last before after ord sale good run y w
    have h := RegistryIdentity.extract R F (domain (histories cut day) q.reading) H y w.1
    have projected := bank_projection p q terms b other c a out cut day amount x comparison u f closed hearing pool cash onDay d m g acct bank gap grp src endFile last y.1 h
    obtain ⟨t,z,allowed,view⟩ := (BookBankGap.range_exact ..).mp projected
    obtain ⟨rfl,rfl⟩ := inject_sheet (eq.symm.trans view)
    rw [← Option.some.inj (hs.symm.trans (hit .distribution)),← Option.some.inj (hv.symm.trans (hit .liability))]
    exact ⟨Option.some.inj ((hit .penalty).symm.trans penalty),allowed⟩
  rintro ⟨penalty,allowed⟩
  obtain ⟨old,w⟩ := good.2 H ⟨rfl,rfl⟩
  have h := RegistryIdentity.extract R F _ _ old w
  let sheet := BookBankGap.sheet (choice .distribution) (choice .liability)
  have possible : BookBankGap.possible bank gap q.reading sheet :=
    (BookBankGap.range_exact ..).mpr ⟨_,_,allowed,rfl⟩
  have moved := exchange p q terms b other c a out cut day amount x comparison u f closed hearing pool cash onDay d m g acct bank gap grp src endFile last old.1 h sheet possible
  obtain ⟨locals,ok⟩ := (RegistryIdentity.exact R F (domain (histories cut day) q.reading) H _).mpr moved
  obtain ⟨y,wY,same,reg⟩ := Identity.regularize File [] (update old.1 sheet,locals) ok
  have base : runAt File [] y := ⟨wY,reg⟩
  obtain ⟨s,v,hs,hv,eq⟩ := read_bank p q terms b other c a out cut day amount x comparison u f closed hearing pool cash onDay d m g acct bank gap grp src endFile last before after ord sale good run y base
  have sameBank : bankAt y.1 = sheet := congrArg bankAt same
  obtain ⟨es,ev⟩ := inject_sheet (eq.symm.trans sameBank)
  refine ⟨y,base,?_⟩
  intro k
  cases k
  · exact (read_penalty p q terms b other c a out cut day amount x comparison u f closed hearing pool cash onDay d m g acct bank gap grp src endFile last before after ord sale good run y base).trans (congrArg some penalty.symm)
  · exact hs.trans (congrArg some es)
  exact hv.trans (congrArg some ev)

end Obligations.Audit.BookFill.Documents
