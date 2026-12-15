import Audit.BookSettledRows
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
variable (court : PostedPayments String Party)
local notation "B" => court
variable (m : Resale String Party)
variable (g : DealFacts String Party) (acct : Collection String Party d)
variable (bank : BookBankGap.Case) (gap : Option Int)
variable {K : Type} [DecidableEq K] (grp : Block K) (src : grp.Source)
variable (endFile : Finale Party) (last : LastGroup grp)
local notation "S" => closeRows endFile grp last
local notation "T" => Block.add grp src S


local notation "A" => withBank bank gap T
local notation "J" => withTitle p d m onDay cut g acct A
local notation "Y" => plus p b other c (withCharges p q (withOffset q x comparison (withActor q u f closed (datedBond p hearing out pool cash onDay (withoutResale p b cut d m J)))))
local notation "D" => rest terms Y
local notation "R" => refsAt (location p cut day D)
local notation "W" => whole p B a b other cut day amount D
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
local notation "Plan" => BookColumns.plan R W
local notation "Mark" => BookBasis.docketMark (X := _) court cut day amount

def empty91 := BookSettled.checked R (Plan) (Mark) q.reading (histories cut day) (BookSettled.keep false)

theorem empty_certificate (ok : BookSanctions.valid q)
    (ord : b ≤ a) (cap : b ≤ principal p) (base : aligned p q b)
    (prior : matchesLast p out b) (posted : matchesLast p court b)
    (fault : faultOK q f closed) (same : connected q u f closed)
    (bondOK : heard p hearing = .ok b) (balance : out.file.balances onDay = .ok pool)
    (actual : Surety.Distribution)
    (paidOut : pool.distribute cash (choose q.reading terms .priority) = .ok actual)
    (act : actorOK q u) (deal : ResaleOK p d m onDay cut)
    (valid : TitleOK p d m cut g acct) (doc : sameDocument p d m cut g)
    (legal : grp.valid terms q.reading src) (endOK : FinalOK endFile q.reading)
    (allowed : BookSanctions.allowed q x) (bankTest : bankOK bank gap = true)
    (debt : court.file.loan.id = p.opening.loan.id)
    (undertaking : court.file.terms.id = p.opening.terms.id)
    (firstDue : due p p.opening = .ok a) (secondDue : due p (first p) = .ok b)
    (dueNow : court.file.collectiblePrincipal day p.demand none p.imputation = .ok amount) :
    empty91 p q terms b other c a out cut day amount x comparison u f closed hearing
      pool cash onDay d court m g acct bank gap grp src endFile last := by
  have fixed := empty_static p q b other c out cut x comparison u f closed hearing
    pool cash onDay d m g acct bank gap grp src endFile last
  have checked := empty_works p q terms b other c a out cut day amount x comparison u f closed hearing
    pool cash onDay d court m g acct bank gap grp src endFile last ok ord cap base prior posted fault same
    bondOK balance actual paidOut act deal valid doc legal endOK allowed bankTest
  unfold empty91
  apply BookSettled.project
  apply (BookGround.exact R (Plan) (Mark) q.reading (histories cut day)
    ⟨stamp cut day [],rfl⟩ (fun h _ i => active p court a b other cut day amount terms Y i.1 h)).mpr
  apply (BookBasis.oneFile p court a b other cut day amount terms q.reading Y debt undertaking
    firstDue secondDue ord dueNow fixed []).mpr
  exact (BookBasis.anchor105 _ _ _ _ _ _ _ _ _ _ _ ord fixed []).mp checked

end Obligations.Audit.BookFill
