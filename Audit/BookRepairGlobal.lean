import Audit.BookRepairClose
namespace Obligations.Audit.BookRepairDefault
open BookFill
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
variable {K : Type} [DecidableEq K] (grp : Block K) (src dst : grp.Source)
variable (endFile : Finale Party) (last : LastGroup grp)
local notation "S" => closeRows endFile grp last
local notation "T" => Block.add grp src S

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
local notation "Test" => completeBook p q terms b other c a out cut day amount x comparison u f closed hearing
      pool cash onDay d m g acct bank gap
variable (diff : K → Prop) (query : grp.values → Prop)

def observed :=
  Test T ∧ ∃ y, grp.solved terms q.reading src y ∧ query y

theorem move (ok : BookSanctions.valid q)
    (run : p.post = .ok out) (before : due p p.opening = .ok a) (after : due p (first p) = .ok b)
    (ord : b ≤ a) (cap : b ≤ principal p) (link : sameClaim p q out)
    (fault : faultOK q f closed) (same : connected q u f closed)
    (bondOK : heard p hearing = .ok b) (sale : Realized p q terms out cut day amount pool cash onDay d)
    (act : actorOK q u) (initial : balancedBefore p) (deal : ResaleOK p d m onDay cut)
    (valid : TitleOK p d m cut g acct)
    (legal : grp.valid terms q.reading src) (nextOK : grp.valid terms q.reading dst)
    (pass : forward terms q.reading grp src dst diff) (stable : outside grp diff query) :
    observed p q terms b other c a out cut day amount x comparison u f closed hearing
      pool cash onDay d m g acct bank gap grp src endFile last query →
    observed p q terms b other c a out cut day amount x comparison u f closed hearing
      pool cash onDay d m g acct bank gap grp dst endFile last query := by
  rintro ⟨full,y,hy,check⟩
  obtain ⟨z,hz,eq⟩ := pass y hy
  refine ⟨?_,z,hz,stable y z (fun i hi => Classical.byContradiction fun ne => hi ((eq i).mp ne)) check⟩
  have input := (block_all p q terms b other c a out cut day amount x comparison u f closed hearing
      pool cash onDay d m g acct bank gap grp src S
    ok run before after ord cap link fault same bondOK sale act initial deal valid y legal hy).mp full
  apply (block_all p q terms b other c a out cut day amount x comparison u f closed hearing
      pool cash onDay d m g acct bank gap grp dst S
    ok run before after ord cap link fault same bondOK sale act initial deal valid z nextOK hz).mpr
  refine ⟨input.1,fun files => ?_⟩
  obtain ⟨ready,n,bounds,result,v,ledger,tail,h₁,h₂,h₃,fit⟩ := input.2 files
  exact ⟨ready,n,bounds,result,v,ledger,tail,h₁,h₂,h₃,
    finalStable endFile terms q.reading grp files last
      (compose32 p q b other c a cut x onDay d m g acct n result v (bankTail ledger (grp.append y tail)))
      _ (fun _ => rfl) fit⟩

theorem transfer105 (ok : BookSanctions.valid q)
    (run : p.post = .ok out) (before : due p p.opening = .ok a) (after : due p (first p) = .ok b)
    (ord : b ≤ a) (cap : b ≤ principal p) (link : sameClaim p q out)
    (fault : faultOK q f closed) (same : connected q u f closed)
    (bondOK : heard p hearing = .ok b) (sale : Realized p q terms out cut day amount pool cash onDay d)
    (act : actorOK q u) (initial : balancedBefore p) (deal : ResaleOK p d m onDay cut)
    (valid : TitleOK p d m cut g acct)
    (legal : grp.valid terms q.reading src) (nextOK : grp.valid terms q.reading dst)
    (pass : transfer terms q.reading grp src dst diff) (stable : outside grp diff query) :
    observed p q terms b other c a out cut day amount x comparison u f closed hearing
      pool cash onDay d m g acct bank gap grp src endFile last query ↔
    observed p q terms b other c a out cut day amount x comparison u f closed hearing
      pool cash onDay d m g acct bank gap grp dst endFile last query :=
  ⟨move p q terms b other c a out cut day amount x comparison u f closed hearing
      pool cash onDay d m g acct bank gap grp src dst endFile last diff query
    ok run before after ord cap link fault same bondOK sale act initial deal valid legal nextOK pass.1 stable,
   move p q terms b other c a out cut day amount x comparison u f closed hearing
      pool cash onDay d m g acct bank gap grp dst src endFile last diff query
    ok run before after ord cap link fault same bondOK sale act initial deal valid nextOK legal pass.2 stable⟩

end Obligations.Audit.BookRepairDefault
