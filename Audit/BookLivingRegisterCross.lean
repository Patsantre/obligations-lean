import Audit.BookLivingRegisterShared
import Audit.BookLivingRegisterMaturity
namespace Obligations.Audit.BookLivingRegister
open BookNamedBond (Scenario consistent)
open BookPrioritySheet BookChoiceGroups BookRemedies BookFill
open PersonalLiquidationConsistency (Sequence)
open PartialPerformanceConsistency
open BookFill.ChargeTests BookSuretyPayment ParagraphSources Paragraphs
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
set_option quotPrecheck false
variable (part objected intact yes : Bool) (seq : Sequence) (delta : Int)
variable (f : File) (g : Option Pick) (a : Account) (m : Menu)
variable (mail : BookChoiceGroups.Mail) (gs : Grants)
variable (x : Case) (xs : List Case) (detail : Bool) (prices : BookCostRegister.Prices) (limit : BookActRegister.Horizon)


open MaintenancePayments MaintenanceConsistency
local notation "Sheet" => shared part objected intact yes seq delta f g a m mail gs x xs detail prices limit

def cut (y : View) (r : Mode) (i : Option Nat) (d : Nat) := ((y r).2 i).map (fun z => z d)

theorem onSheet105 (h : Sheet) (w : Case) (mem : w ∈ x :: xs)
    (r : Mode) (i : Option Nat) (u : i ∈ options (bank w)) (d : Nat) :
    cut (result x) r i d = some (observed (file w r i) d) := by
  rw [((together105 ..).mp h).2 w mem]
  simp only [cut,result,if_pos u,Option.map]

theorem separated105 (h : Sheet) (w : Case) (mem : w ∈ x :: xs)
    (r : Mode) (q : Option BookFXRegister.Quote) (c : BookFXRegister.conditional (bank w) q)
    (i j d : Nat) (u : BookFXRegister.inside w.1.1.2.window i)
    (v : BookFXRegister.inside w.1.1.2.window j)
    (left : i ≤ d) (right : d < j) (pos : 0 < paid w) :
    cut (result x) r (some i) d ≠ cut (result x) r (some j) d ↔
      ∃ l, past w r d = .ok l := by
  rw [onSheet105 part objected intact yes seq delta f g a m mail gs x xs detail prices limit h w mem r _ (fromWindow w q c i u) d,
      onSheet105 part objected intact yes seq delta f g a m mail gs x xs detail prices limit h w mem r _ (fromWindow w q c j v) d,Ne,Option.some.injEq]
  exact separated w r i j d left right pos

theorem merged105 (h : Sheet) (w : Case) (mem : w ∈ x :: xs)
    (r : Mode) (i j d : Nat) (u : some i ∈ options (bank w)) (v : some j ∈ options (bank w))
    (left : i ≤ d) (right : j ≤ d) (p : ordered w r d i) (t : ordered w r d j)
    (same : alike (plan w.2.award r) i j) :
    cut (result x) r (some i) d = cut (result x) r (some j) d := by
  rw [onSheet105 part objected intact yes seq delta f g a m mail gs x xs detail prices limit h w mem r _ u d,onSheet105 part objected intact yes seq delta f g a m mail gs x xs detail prices limit h w mem r _ v d,
      merged w r i j d left right p t same]

theorem claim105 (h : Sheet) (w : Case) (mem : w ∈ x :: xs)
    (b : BookLiving.Pair Nat) (ok : b.makeAward = .ok w.2.award)
    (i : Option Nat) (u : i ∈ options (bank w)) (d : Nat) (mature : w.2.award.second.dueDay ≤ d)
    (l : MaintenancePayments.Ledger) (posted : (cut (result x) .terms i d).map Snapshot.journal = some (.known l))
    (n : Nat) (amount : ((result x .terms).1).2 = .known n) :
    (∃ z, max (b.base*b.first.val) (b.base*b.old.val) = z*b.old.val ∧ z ≤ n) ∧
    bookedTotal l = sum (file w .terms i).transfers d ∧
    w.2.award.claimAsOf (file w .terms i).transfers .second d =
      .ok (Money.paymentDuty w.2.award.payer w.2.award.recipient id
        (n - (l.credited.second - w.2.award.second.collectionCosts))) := by
  rw [onSheet105 part objected intact yes seq delta f g a m mail gs x xs detail prices limit h w mem .terms i u d] at posted
  rw [((together105 ..).mp h).2 w mem] at amount
  apply BookLiving.claim b w.2.award ok _ d mature l _ n
  · change tag ((MaintenanceIndexation.installmentAmount w.2.award.purpose w.2.award.initialAmount
        w.2.award.second.method w.2.award.second.amountByTerms w.2.award.second.rounding).mapError Issue.indexation) = .known n at amount
    cases k : MaintenanceIndexation.installmentAmount w.2.award.purpose w.2.award.initialAmount
        w.2.award.second.method w.2.award.second.amountByTerms w.2.award.second.rounding <;>
      simp [k,Except.mapError,tag] at amount ⊢
    exact amount
  · exact ((readExact ..).mpr (Option.some.inj posted).symm).symm

end Obligations.Audit.BookLivingRegister
