import Audit.BookFixedCases
namespace Obligations.Audit.BookFill.Sales.Timed
open Consistency Composition BookReadings BookChronology Identity Events Surety
variable {Id P I : Type} [DecidableEq Id] [DecidableEq P]
open Origin
variable {a : Archive P} {rows : List (Notice String)}
  (ds : I → Issue a rows sarbash) (f : Policy P)
local notation "S" => applyPolicy (submissions ds) f
local notation "C" => fun i => updated (certified ds f i)
local notation "H" => historiesFrom C
local notation "M" => simultaneous105 C (links C) H (ties S)
namespace Fixed

theorem same_day (i j : I)
    (key : (entries ds f i).key = (entries ds f j).key)
    (terms : (entries ds f i).terms = (entries ds f j).terms)
    (cut : (certified ds f i).source.cut = (certified ds f j).source.cut)
    (known : (certified ds f i).source.day = (certified ds f j).source.day)
    (order : (ds i).order = (ds j).order) :
    compatible (entries ds f i) (entries ds f j) := by
  refine ⟨terms,.inl ?_⟩
  let c := fun k => (certified ds f k).source
  have debt : debtOf (c i).p = debtOf (c j).p := congrArg Prod.fst key
  have paid : (c i).p.suretyPayment.day = (c j).p.suretyPayment.day := congrArg Prod.fst terms
  have eff : (ds i).deal.effective = (ds j).deal.effective := congrArg (fun t => t.2.2.2.2.1) terms
  have read (k) : readLots rows (debtOf (c k).p) (c k).p.suretyPayment.day
      (c k).cut (c k).day = some (ds k).data.lots := ((calculate_exact ..).mp (certified ds f k).read).read
  change (c i).cut = (c j).cut at cut
  change (c i).day = (c j).day at known
  have h := read i
  rw [debt,paid,cut,known,read j] at h
  change total ((ds i).data.lots.filter (includeAt (ds i).deal.effective (ds i).order)) =
    total ((ds j).data.lots.filter (includeAt (ds j).deal.effective (ds j).order))
  rw [eff,order,Option.some.inj h]

def version (i j : I) := (certified ds f i).source.cut = (certified ds f j).source.cut ∧
  (certified ds f i).source.day = (certified ds f j).source.day

theorem version105 (order : ∀ i j, version ds f i j →
    (entries ds f i).key = (entries ds f j).key → (ds i).order = (ds j).order) :
    JointlyRealizable (shared ds f (version ds f)) ↔
      ∀ i j, version ds f i j → (entries ds f i).key = (entries ds f j).key →
        (entries ds f i).terms = (entries ds f j).terms := by
  rw [shared105]
  exact ⟨fun h i j e k => (h i j e k).1,
    fun h i j e k => same_day ds f i j k (h i j e k) e.1 e.2 (order i j e k)⟩

end Fixed
end Obligations.Audit.BookFill.Sales.Timed
