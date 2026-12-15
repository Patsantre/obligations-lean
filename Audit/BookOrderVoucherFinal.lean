import Audit.BookOrderVoucherExplain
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
local notation "keysAt" => keyOf vs (reference ∘ vs)
local notation "done" => documented ds policy vs ids gs reviews outs paths portionId start extra face early docs

theorem ordered_exact (h : filed ds policy vs) (cover : ∀ i, i ∈ ids) (base : done) :
    admits a.journal rows vs ids early = true ↔ scheduled ds policy vs ids early := by
  obtain ⟨prior,_,_,_,rowOk,_⟩ := base
  obtain ⟨_,_,u,ok,_,_,joint,_⟩ := prior.1.1.1
  rw [Fixed.shared105,computed] at joint
  simp only [admits,List.any_eq_true,Portfolio.arrangements_exact,Bool.and_eq_true,
    Portfolio.strict_enough ds policy vs h,forced_exact ds policy vs ids early h,
    Timeline.possible_exact,scheduled,Portfolio.signed_eq]
  constructor
  · rintro ⟨o,m,all,r,c,k⟩
    obtain ⟨a,b⟩ := (join r _ _).mp k
    refine ⟨o,m,r,explains_rows ds policy vs ids gs reviews outs start face early docs h cover rowOk r c b,
      c,a,b,?_,all⟩
    rw [Fixed.shared105,computed]
    simpa using joint
  rintro ⟨o,m,r,_,c,a,b,_,all⟩
  exact ⟨o,m,all,r,c,(join r _ _).mpr ⟨a,b⟩⟩

def verify (j : Journal String P) (rows : List (Notice String)) (vs : I → Input P)
    (ids : List I) (gs : I → DealFacts String P) (reviews : I → BookFill.Review P)
    (outs : I → Rival.Report P) (paths : I → DebtPath P) (portionId : I → String)
    (start : I → Nat) (extra : List (Offer P)) (face : DebtId → Nat)
    (early : Early) (docs : List (Voucher P)) :=
  (audit j rows vs ids gs reviews outs paths portionId start extra face early docs).map fun pass =>
    pass && admits j rows vs ids early

theorem verify105 (h : filed ds policy vs) (cover : ∀ i, i ∈ ids)
    (g : ∀ i, gs i = (ds i).facts) (auth : Rival.aligned ds policy) :
    verify a.journal rows vs ids gs reviews outs paths portionId start extra face early docs = some true ↔
      done ∧ scheduled ds policy vs ids early := by
  have eq (b : Option Bool) (x : Bool) :
      b.map (fun p => p && x) = some true ↔ b = some true ∧ x = true := by
    cases b <;> simp
  rw [verify,eq,documents105 ds policy vs ids gs reviews outs paths portionId start extra face early docs h cover g auth]
  exact and_congr_right (ordered_exact ds policy vs ids gs reviews outs paths portionId start extra face early docs h cover)
end Slices.Vouchers
end Timeline
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
