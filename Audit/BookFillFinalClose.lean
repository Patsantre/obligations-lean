import Audit.BookFillFinalFields
namespace Obligations.Audit.BookFill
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

theorem close_exact (ok : BookSanctions.valid q)
    (run : p.post = .ok out) (before : due p p.opening = .ok a) (after : due p (first p) = .ok b)
    (ord : b ≤ a) (cap : b ≤ principal p) (link : sameClaim p q out)
    (fault : faultOK q f closed) (same : connected q u f closed)
    (bondOK : heard p hearing = .ok b) (sale : Realized p q terms out cut day amount pool cash onDay d)
    (act : actorOK q u) (initial : balancedBefore p) (deal : ResaleOK p d m onDay cut)
    (valid : TitleOK p d m cut g acct)
    (answers : grp.values) (legal : grp.valid terms q.reading src)
    (endOK : FinalOK endFile q.reading)
    (computed : grp.solved terms q.reading src answers) :
    completeBook p q terms b other c a out cut day amount x comparison u f closed hearing
      pool cash onDay d m g acct bank gap T ↔
    sameDocument p d m cut g ∧ BookSanctions.allowed q x ∧ bankOK bank gap = true := by
  rw [block_all p q terms b other c a out cut day amount x comparison u f closed hearing
    pool cash onDay d m g acct bank gap grp src S ok run before after ord cap link
    fault same bondOK sale act initial deal valid answers legal computed]
  constructor
  · rintro ⟨doc,all⟩
    obtain ⟨_,_,_,z,_,y,_,paid,_,possible,_⟩ := all []
    exact ⟨doc,(BookSanctions.extend q ok x).mp ⟨z,paid⟩,
      (bankOK_exact _ _ _).mpr ⟨y,possible⟩⟩
  rintro ⟨doc,allowed,bankTest⟩
  obtain ⟨y,possible⟩ := (bankOK_exact bank gap q.reading).mp bankTest
  obtain ⟨z,paid⟩ := (BookSanctions.extend q ok x).mpr allowed
  obtain ⟨v,hv⟩ := DefaultInterestConsistency.interest_realizable _ ok.1
  have good := final_valid endFile terms q.reading endOK
  obtain ⟨answer,ha⟩ := final_exists endFile terms q.reading good
  refine ⟨doc,fun files => ?_⟩
  let summary := summaryOf B cut day files
  have bounds := (range cut day amount summary _).mp
    (endpoints cut day amount summary (summary_ok B cut day files).2).1
  let report := finalReport endFile answer
  let o := compose32 p q b other c a cut x onDay d m g acct (lo amount summary) z v
    (bankTail (V := grp.extend (FinalValue endFile)) y (grp.append answers report))
  have done := close_all endFile terms q.reading grp files last good answer ha o (fun _ => rfl)
  exact ⟨done.1,_,bounds,z,v,y,report,paid,hv,possible,done.2⟩

end Obligations.Audit.BookFill
