import Audit.BookOrderVoucherMatch
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I K : Type} [DecidableEq P]
namespace Timeline
namespace Slices.Vouchers
variable {a : Archive P} {rows : List (Notice String)}
variable (ds : I → Draft a rows) (policy : Policy P)
    (vs : I → Input P) (ids : List I)
variable (gs : I → DealFacts String P) (reviews : I → BookFill.Review P)
  (outs : I → Rival.Report P)
variable (paths : I → DebtPath P) (portionId : I → String)
variable (start : I → Nat) (extra : List (Offer P)) (face : Debt String → Nat)
open Subsidiary (Portion)
variable (early : Early) (docs : List (Voucher P))

variable (ts : I → Parsed P)
local notation "allRows" => issueAll vs ids gs reviews outs start early ts
local notation "required" => requirements vs ids gs reviews outs start face early docs ts

def assigned (r : Record P) (u : Nat) := ∃ v ∈ docs, v.ref = r ∧ covers v u

def traced := ∀ d, ∀ z ∈ ledger docs d, ∀ u, z.span.lo ≤ u → u < z.span.hi →
  ∃ r ∈ allRows, r.key.1 = d ∧ r.time = z.time ∧ r.early = z.beforeTiedSales ∧
    assigned docs r u ∧ ∀ s, s.key.1 = d → assigned docs s u → s = r

theorem trace (ok : required) :
    traced vs ids gs reviews outs start early docs ts := by
  intro d z mem u lo hi
  obtain ⟨v,m,e,p,k,rfl⟩ := (origin docs d z).mp mem
  refine ⟨v.ref,(ok.2.1 _).mpr ⟨v,m,rfl⟩,e,rfl,rfl,⟨v,m,rfl,p,k,lo,hi⟩,?_⟩
  rintro _ a ⟨w,n,rfl,cover⟩
  exact congrArg Voucher.ref (no_double face docs ok.1 w v n m (a.trans e.symm)
    u cover ⟨p,k,lo,hi⟩)

theorem document (ok : required) (r : Record P) (m : r ∈ allRows) :
    ∃ v ∈ docs, v.ref = r ∧ proper face v ∧
      ∀ w ∈ docs, w.ref.key = r.key → w = v := by
  obtain ⟨v,n,rfl⟩ := (ok.2.1 _).mp m
  exact ⟨v,n,rfl,ok.1.1 _ n,fun w k => same_key face docs ok.1 w v k n⟩

theorem named (ok : required) (i : I) (m : i ∈ ids) :
    ∃ a ∈ docs, ∃ b ∈ docs, a.ref = seller (vs i) (ts i) (gs i) (outs i) (start i) ∧
      b.ref = rival (vs i) (gs i) (reviews i) (outs i) (start i) ∧
      (domain face (vs i).debt).covered a.spans +
      (domain face (vs i).debt).covered b.spans = (outs i).discharged := by
  obtain ⟨a,ma,ea,pa,_⟩ := document vs ids gs reviews outs start face early docs ts ok
    (seller (vs i) (ts i) (gs i) (outs i) (start i))
    ((Composition.member_bind ..).mpr ⟨i,m,.head _⟩)
  obtain ⟨b,mb,eb,pb,_⟩ := document vs ids gs reviews outs start face early docs ts ok
    (rival (vs i) (gs i) (reviews i) (outs i) (start i))
    ((Composition.member_bind ..).mpr ⟨i,m,.tail _ (.head _)⟩)
  have x := pa.2.1
  have y := pb.2.1
  rw [ea] at x
  rw [eb] at y
  refine ⟨a,ma,b,mb,ea,eb,?_⟩
  exact (congrArg (fun n => n + _) x).trans
    ((congrArg (Nat.add _) y).trans (rowAmounts _ _ _ _ (reviews i) _ (start i) (ok.2.2 i)).1)
end Slices.Vouchers
end Timeline
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
