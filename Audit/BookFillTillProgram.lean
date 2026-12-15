import Audit.BookFillTillJoin
namespace Obligations.Audit.BookFill
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Party X : Type} {V : X → Type}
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
open IndependentGuarantee.GuarantorLiability (Award Interest)
open IndependentGuarantee.BeneficiaryLiability (Shares)
variable (l : BookBank.Ledger Party) (candidate : Party) (rates : Interest) (award : Award String Party)
variable (ex : IndependentGuarantee.Examination.Report String Party)
  (pause : IndependentGuarantee.GuaranteeResponse.Suspension String)
variable (loss : Nat) (proved : Option Shares) (limitLoss : loss ≤ l.contract.paid)
  (proof : ∀ sh, proved = some sh → GuaranteeLossConsistency.feasible (BookBank.pockets l) loss sh)
  (gap : Option Int)
variable (price : BookDeposit.Ledger Party) (side : Bool) (damage : Nat)
local notation "G" => securityBlock Party
local notation "H" => combineSource (guarantee Party) (priceBlock Party) (distinctPrice Party)
  (guaranteeSource l candidate ex pause) (priceSource price side damage)
variable (path : DebtPath Party) (attempt : BookCash.Attempt String Party) (review : Review Party)
local notation "M" => successionBlock Party
local notation "N" => combineSource (securityBlock Party) (pathBlock Party) (pathApart Party) H
  (pathRows path price attempt)
variable {second : BookDeposit.Ledger Party} (w : GroupFile second)
local notation "J" => pluralBlock w
local notation "Y" => combineSource M (groupBlock w) (groupApart w) N (groupSource w)
variable (job : WorkCase Party)
local notation "Z" => workBundle w
local notation "U" => combineSource J (workBlock Party) (workApart w) Y (workSource job)
variable (e : ExchangeCase w)
local notation "E" => exchangeBundle w
local notation "O" => combineSource Z (exchangeBlock Party) (exchangeApart w) U (exchangeSource e)
variable {Bank : Type} [DecidableEq Bank] (till : Till Party Bank)
local notation "K" => tillBundle w till
local notation "C" => combineSource E (tillBlock till) (tillApart w till) O (tillSource till)
local notation "L" => BookBankGap.fromLedger l award loss proved limitLoss proof
variable (s : Supply String Party (Block.fields (tillBundle w till) String Party V) (Block.remaining (tillBundle w till)))
local notation "T" => Block.add K C s
local notation "A" => withBank L gap T
local notation "S" => withTitle p d m onDay cut g acct A
local notation "D" => rest terms (plus p b other c (withCharges p q (withOffset q x comparison (withActor q u f closed (withBond p hearing B pool cash (withIV p b cut d m S))))))
local notation "R" => refsAt (location p cut day D)
local notation "W" => whole p B a b other cut day amount D


theorem ninetyTwo_program (tail : (k : X) → V k) (ok : BookSanctions.valid q)
    (run : p.post = .ok out) (before : due p p.opening = .ok a) (after : due p (first p) = .ok b)
    (ord : b ≤ a) (cap : b ≤ principal p) (link : sameClaim p q out)
    (fault : faultOK q f closed) (same : connected q u f closed)
    (bondOK : heard p hearing = .ok b) (sale : Realized p q terms out cut day amount pool cash onDay d)
    (act : actorOK q u) (initial : balancedBefore p) (deal : ResaleOK p d m onDay cut)
    (valid : TitleOK p d m cut g acct)
    (matchDoc : sameDocument p d m cut g) (allowed : BookSanctions.allowed q x)
    (checked : BookBank.inspected l candidate rates award)
    (clause : terms.clause = .prohibited) (recorded : resumed l ex pause)
    (linkedTill : TillLink till q) (okWork : WorkOK job) (connectedPrice : linkedPrice l price) (okPath : PathOK path) (okAttempt : AttemptOK price attempt)
    (available : bankOK L gap = true)
    (keys : List (Columns (BookBankGap.Field ⊕ (((((((GKey ⊕ PriceKey) ⊕ PathKey) ⊕ GroupKey) ⊕ WorkKey) ⊕ ExchangeKey) ⊕ TillKey) ⊕ X)))) :
    ∀ files : Lawsuits String Party,
      passesTest R (BookColumns.plan R W) q.reading ⟨stamp cut day files,ninetyTwoRows,keys⟩ := by
  obtain ⟨a1,tr,_,h1⟩ := guarantee_read l candidate rates award ex pause terms q.reading checked clause recorded
  obtain ⟨base,h2,_⟩ := price_reading l price side damage terms q.reading connectedPrice
  have a2 := price_valid l price side damage terms q.reading connectedPrice
  have legal : Block.valid terms q.reading G H := (combined_valid ..).mpr ⟨a1,a2⟩
  let values := combineValues (guarantee Party) (priceBlock Party) (distinctPrice Party)
    (gValues l tr) (priceAnswers price side damage base)
  have computed : Block.solved terms q.reading G H values := (combined_solved ..).mpr ⟨h1,h2⟩
  have a3 := path_legal path price attempt terms q.reading okPath okAttempt
  obtain ⟨answers,solution⟩ := path_exists path price attempt terms q.reading okPath okAttempt
  let results := combineValues (securityBlock Party) (pathBlock Party) (pathApart Party) values answers
  have admissible : Block.valid terms q.reading M N := (combined_valid ..).mpr ⟨legal,a3⟩
  have complete : Block.solved terms q.reading M N results := (combined_solved ..).mpr ⟨computed,solution⟩
  have a4 := group_valid w terms q.reading
  obtain ⟨plural,sol⟩ := Block.exists_solution _ _ _ _ a4
  let full := combineValues M (groupBlock w) (groupApart w) results plural
  have admissibleAll : Block.valid terms q.reading J Y := (combined_valid ..).mpr ⟨admissible,a4⟩
  have solvedAll : Block.solved terms q.reading J Y full := (combined_solved ..).mpr ⟨complete,sol⟩
  have a5 := work_valid job terms q.reading okWork
  obtain ⟨ys,wy⟩ := Block.exists_solution _ _ _ _ a5
  let final := combineValues J (workBlock Party) (workApart w) full ys
  have admissibleFinal : Block.valid terms q.reading Z U := (combined_valid ..).mpr ⟨admissibleAll,a5⟩
  have solvedFinal : Block.solved terms q.reading Z U final := (combined_solved ..).mpr ⟨solvedAll,wy⟩
  have a6 := exchange_valid e terms q.reading
  obtain ⟨answers6,w6⟩ := Block.exists_solution _ _ _ _ a6
  let extended := combineValues Z (exchangeBlock Party) (exchangeApart w) final answers6
  have legal6 : Block.valid terms q.reading E O := (combined_valid ..).mpr ⟨admissibleFinal,a6⟩
  have solved6 : Block.solved terms q.reading E O extended := (combined_solved ..).mpr ⟨solvedFinal,w6⟩
  have a7 := till_valid till terms q.reading linkedTill.checked
  obtain ⟨answers7,w7⟩ := Block.exists_solution _ _ _ _ a7
  let extended7 := combineValues E (tillBlock till) (tillApart w till) extended answers7
  have legal7 : Block.valid terms q.reading K C := (combined_valid ..).mpr ⟨legal6,a7⟩
  have solved7 : Block.solved terms q.reading K C extended7 := (combined_solved ..).mpr ⟨solved6,w7⟩
  exact block_program p q terms b other c a out cut day amount x comparison u f closed hearing
    pool cash onDay d m g acct L gap K C s tail ok run before after ord cap link
    fault same bondOK sale act initial deal valid matchDoc allowed ((bankOK_exact _ _ _).mp available)
    extended7 legal7 solved7 _ (till_cover w till) keys

end Obligations.Audit.BookFill
