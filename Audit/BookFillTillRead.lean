import Audit.BookFillTill
namespace Obligations.Audit.BookFill
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings
open Surety (Moment)
open PaymentAllocation RecipientPayment BookRevaluation
variable {P B : Type} [DecidableEq P] [DecidableEq B]
variable (d : Till P B) (t : BookReadings.Terms) (r : Profile)
local notation "G" => d.file
local notation "C" => d.cash
local notation "A" => d.before
local notation "Z" => d.after
local notation "H" => d.file.horizon
local notation "W" => d.file.wires
local notation "X" => d.file.first
local notation "F" => d.file.fx
local notation "R" => d.file.profile
local notation "M" => BookCash.assessment G C A
local notation "D" => docket G d.days
local notation "O" => opening W F
local notation "V" => assess W R O d.transfer d.file.first.day
local notation "J" => tillBlock d
local notation "S" => tillSource d
set_option maxHeartbeats 1500000

theorem till_valid (ok : TillOK d r) : Block.valid t r J S := by
  have clock (m : Moment) : m.before m = false := by simp [Moment.before]
  have cond : conditions G d.days := ok.accepted.2.2.2.2.2.2.2.2
  have useOK := cond.2.1
  obtain ⟨tail,vis,_⟩ := BookUse.first _ _ _ _ _ useOK
  have le := BookWires.in_cut W d.file.horizon.cut.day d.file.wires.rows X
    (by rw [vis]; exact .head _)
  have time := useOK.2.1
  have dated : d.file.horizon.known.before ⟨d.file.first.day,0⟩ = false := by
    simp [Moment.before] at time ⊢
    omega
  intro i
  cases i
  · exact clock _
  · exact ⟨clock _,clock _⟩
  · exact clock _
  · exact ⟨clock _,rfl⟩
  · exact ⟨time,ok.early.1,ok.early.2.2.1⟩
  · exact clock _
  · exact clock _
  · exact dated
  · exact cond.2.2.2.2.2.2.2.2
  · exact cond.2.2.2.2.1
  · exact cond.2.2.2.2.2.1.2.2.2.1

variable (y : (tillBlock d).values)
def matchesTill (x : BookCash.Result String P d.goods) :=
  y .proper = x.2.verdict ∧ y .recipient = x.2.money.received ∧
  y .payer = x.2.money.third ∧ y .use = Except.ok x.1.usePayment ∧
  y .loss = (x.1.initialLoss,d.file.conduct.net - (BookSanctions.payments D).damages) ∧
  y .conduct = BookLoss.finding D d.file.conduct ∧ y .cap = x.1.limit

theorem cash_read (ok : TillOK d r) (h : Block.solved t r J S y)
    (x : BookCash.Result String P d.goods)
    (w : Witness (BookCash.model G C A Z d.days) (BookRevaluation.date G) x) :
    matchesTill d y x := by
  have same := Block.cell_unique t r J S (till_valid d t r ok)
  have laws := BookCash.laws G C A Z d.days x w
  have third : Witness ThirdPartyClaims.model M x.2 := laws .third
  have parts := ((Family.witness_iff ..).mp third).2
  have loss := laws (.civil .loss (by intro bad; cases bad))
  exact ⟨same .proper (h .proper) (parts .standards trivial),
    same .recipient (h .recipient) (parts (.paid .recipient) trivial),
    same .payer (h .payer) (parts (.paid .payer) trivial),
    same .use (h .use) (laws (.civil .usePayment (by intro bad; cases bad))).1,
    same .loss (h .loss) loss.1,same .conduct (h .conduct) loss.2.1,
    same .cap (h .cap) (laws (.civil .limit (by intro bad; cases bad))).1⟩

end Obligations.Audit.BookFill
