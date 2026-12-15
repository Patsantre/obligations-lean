import Audit.BookQueuePeriodsShared
namespace Obligations.Audit.BookQueuePeriods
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
variable (x : Version) (xs : List Version) (detail : Bool) (prices : BookCostRegister.Prices) (limit : BookActRegister.Horizon)

open BookLivingRegister PaymentComponents PaymentAllocation
local notation "Sheet" => shared part objected intact yes seq delta f g a m mail gs x xs detail prices limit

def atDay (v : Chart) (r : Mode) (s : Side) (i : Option Nat) (d : Nat) :=
  (v r s i).map (fun z => z d)

theorem residual105 (h : Sheet) (w : Version) (mem : w ∈ x :: xs)
    (r : Mode) (s : Side) (i : Option Nat) (u : i ∈ options (bank w.1)) (d : Nat)
    (l : MaintenancePayments.Ledger) (n : Nat)
    (posted : (cut (result x.1) r i d).map Snapshot.journal = some (.known l))
    (active : ((file w.1 r i).award.period s).dueDay ≤ d)
    (amount : gross (file w.1 r i).award s = .known n) :
    let c := ((file w.1 r i).award.period s).collectionCosts
    let p := credit l s
    ∃ b : Debt, atDay (chart x) r s i d = some (.known (some (c,b))) ∧
      b.total+p = c+n ∧ ∃ t, (cut (result x.1) r i d).map (fun z => dueAt z s) = some (.known t) ∧
      b.principal ≤ t ∧ (b.principal ≠ t ↔
        PerformanceCostConsistency.earlier (debt c n) (policy w s) .principal = 0 ∧
        0 < c ∧ 0 < n ∧ 0 < p ∧ p < c+n) := by
  obtain ⟨old,all⟩ := (together105 ..).mp h
  have a := BookLivingRegister.onSheet105 part objected intact yes seq delta f g a m mail gs
    x.1 (xs.map Prod.fst) detail prices limit old w.1 (List.mem_map.mpr ⟨w,mem,rfl⟩) r i u d
  rw [a] at posted
  rw [a,all w mem]
  obtain ⟨b,e,k,t,v,q⟩ := ((properExact (file w.1 r i) (policy w s) s d _).mpr rfl).2
    l n (Option.some.inj posted) active amount
  exact ⟨b,by simp only [atDay,chart,if_pos u,Option.map,e],k,t,congrArg some v,q⟩

theorem security105 (h : Sheet) (w : Version) (mem : w ∈ x :: xs)
    (r : Mode) (i : Option Nat) (u : i ∈ options (bank w.1)) (d : Nat)
    (first : w.1.2.award.first.dueDay ≤ d) (second : d < w.1.2.award.second.dueDay) :
    let z := (file w.1 r i).award
    atDay (chart x) r .second i d = some (line (file w.1 r i) (policy w .second) .second d) ∧
    BookImpute.choose (BookImpute.binary z.first.dueDay z.second.dueDay true false) =
      .ok (.firstThen .second) ∧
    (PairTiming.dated z.first.dueDay z.second.dueDay).defaultOrder .securedOtherwise .unsecured d =
      .firstThen .first ∧
    BookImpute.choose (BookImpute.binary z.first.dueDay z.second.dueDay false true) =
      .ok (.firstThen .first) := by
  rw [((together105 ..).mp h).2 w mem]
  refine ⟨by simp [atDay,chart,u],between _ d ?_ ?_⟩
  · simpa only [BookLivingRegister.file,plan,dueDay] using first
  simpa only [BookLivingRegister.file,plan,dueDay] using second

end Obligations.Audit.BookQueuePeriods
