import Audit.BookOrderFormCommonUnionCalendarCourtLocal
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I K : Type} [DecidableEq P]
namespace FromForm
variable {B : Type} [DecidableEq B] (z : Intake.Packet P B)
  (rows : List (Notice String)) (o : Order) (s : Summary String P)
open BookSuretyPayment
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
namespace Common
open Timeline Timeline.Slices Timeline.Slices.Vouchers
namespace Union
namespace Calendar
namespace Court
open Damages.DefaultInterest CurrencyClause
namespace Recovered
variable {ar : Archive P} {rows : List (Notice String)}
variable (ds : I → Draft ar rows) (policy : Policy P)
    (vs : I → Input P) (ids : List I)
variable (gs : I → DealFacts String P) (reviews : I → BookFill.Review P)
  (outs : I → Rival.Report P)
variable (paths : I → DebtPath P) (portionId : I → String)
variable (start : I → Nat) (extra : List (Offer P)) (face : DebtId → Nat)
variable (f g : Early) (docs : List (Voucher P))
local notation "ts" => Vouchers.snapshot ds policy
local notation "reqs" => requirements vs ids gs reviews outs start face f docs ts

theorem determine (cover : ∀ i, i ∈ ids) (ok : reqs) (i : I) :
    agreeOn (vs i).debt f (flags (docs.map Voucher.ref)) (ds i).data.lots := by
  intro x m
  obtain ⟨r,n,key,e⟩ := inSchedule f x (vs i) (ts i) m
  have mem : r ∈ issueAll vs ids gs reviews outs start f ts :=
    (Composition.member_bind ..).mpr ⟨i,cover i,.tail _ (.tail _ n)⟩
  obtain ⟨v,k,h⟩ := (ok.2.1 r).mp mem
  subst r
  exact e.symm.trans (flag_at docs face ok.1 v k _ _ key).symm

theorem keepRequirements (ok : reqs)
    (same : ∀ i, agreeOn (vs i).debt f g (ds i).data.lots) :
    requirements vs ids gs reviews outs start face g docs ts := by
  have e (i : I) := sameSchedule f g (vs i) (ts i) (same i)
  refine ⟨ok.1,?_,?_⟩
  · simpa only [issueAll,issued,e] using ok.2.1
  intro i
  have eq := (filters _ _ _ _ (same i) (vs i).deal.effective).1
  change firstLots _ _ _ (ts i).data.lots = firstLots _ _ _ (ts i).data.lots at eq
  exact ⟨eq ▸ (ok.2.2 i).1,(ok.2.2 i).2⟩

theorem keepVerify (file : filed ds policy vs) (cover : ∀ i, i ∈ ids)
    (ok : reqs) (same : ∀ i, agreeOn (vs i).debt f g (ds i).data.lots) :
    Vouchers.verify ar.journal rows vs ids gs reviews outs paths portionId start extra face f docs =
    Vouchers.verify ar.journal rows vs ids gs reviews outs paths portionId start extra face g docs := by
  have a := (Vouchers.read_exact ds policy vs ids gs reviews outs start face f docs file cover).mpr ok
  have b := (Vouchers.read_exact ds policy vs ids gs reviews outs start face g docs file cover).mpr
    (keepRequirements ds policy vs ids gs reviews outs start face f g docs ok same)
  have e (i : I) := sameOrder f g (vs i) _ (same i)
  simp only [Vouchers.verify,Vouchers.audit,a,b,admits,forced_exact ds policy vs ids f file,
    forced_exact ds policy vs ids g file,edges,e]

end Recovered
end Court
end Calendar
end Union
end Common
end FromForm
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
