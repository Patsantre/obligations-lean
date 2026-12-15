import Audit.BookSiteRegisterBank
namespace Obligations.Audit.BookSiteRegister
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


open BookSite BankPayment
open PerformanceCosts (Role)
local notation "Sheet" => shared part objected intact yes seq delta f g a m mail gs x xs detail prices limit

theorem site105 (h : Sheet) (w : Case) (mem : w ∈ x :: xs) :
    record x.2 = record w.2 ∧ result x = result w := by
  obtain ⟨prior,all⟩ := (together105 ..).mp h
  obtain ⟨ok,k⟩ := all w mem
  have e := (traceExact _ _ (all x (by simp)).1 ok).mp k
  have rows := ((BookEarlyRegister.together105 ..).mp prior).2
  exact ⟨e,sameResult x w e (rows w.1 (List.mem_map.mpr ⟨w,mem,rfl⟩))⟩

local notation "common" => site105 part objected intact yes seq delta f g a m mail gs x xs detail prices limit

theorem wire105 (h : Sheet) (w : Case) (mem : w ∈ x :: xs)
    (p : Endpoint) (ms : List (Move Endpoint)) (ok : chain p 0 ms)
    (first : origin w.2 = p.office) (route : w.2.moves = offices ms)
    (d : Nat) (sent : Endpoint) (transfer : Wire Nat Nat) (role : Role) :
    let r := (record x.2).2 d
    r.place = (location p d ms).office ∧
    charge role d ms = (if role = .debtor then r.debtor else r.creditor) + charge role d (retained ms) ∧
    (routed p ms d sent transfer .sarbash ≠ routed p ms d sent transfer .plenum54 ↔
      sent = location p d ms ∧ sent.bank = transfer.creditorBank ∧
        r.place = transfer.creditorOffice ∧ transfer.payerBank = transfer.creditorBank) := by
  rw [(common h w mem).1]
  dsimp only [record,daily]
  rw [first,route,(project p 0 ms ok).2 d]
  refine ⟨rfl,?_,?_⟩
  · cases role <;> exact splitBill ms d _
  rw [readingGap]
  apply and_congr_right
  rintro rfl
  exact Iff.rfl

open BookEarlyRegister (flagged)
theorem atSite (p : Daily) (v : BookEarlyRegister.Version) (d site : Nat)
    (s : PerformanceTerm.Schedule) (b : Bool) :
    (∃ t, judge p (BookEarlyRegister.readAt v d s) b site = some (t,some true)) ↔
    site = p.place ∧ flagged b (BookEarlyRegister.readAt v d s) = some true := by
  cases s <;> by_cases e : site = p.place <;> simp [BookEarlyRegister.readAt,flagged,judge,e]

theorem refusal105 (h : Sheet) (w : Case) (mem : w ∈ x :: xs) (d site : Nat) (b : Bool) :
    (∃ t, result x d .strict b site = some (t,some true)) ↔
      site = ((record w.2).2 d).place ∧ w.1.2.accepted = false ∧ w.1.2.safe = true ∧
      BookTermRegister.start w.1.1.1 w.1.1.2 false d = some d ∧
      w.1.1.2.allowance ≠ .immediate ∧ (BookEarlyRegister.mode w.1.2 b).permits = false := by
  rw [(common h w mem).2]
  let s := BookTermRegister.advance w.1.1.1 w.1.1.2 false d
  change (∃ t, judge ((record w.2).2 d) (BookEarlyRegister.readAt w.1.2 d s) b site = some (t,some true)) ↔ _
  rw [atSite,BookEarlyRegister.flaggedExact]
  dsimp only [s]
  rw [BookEarlyRegister.onset]

end Obligations.Audit.BookSiteRegister
