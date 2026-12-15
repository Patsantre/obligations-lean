import Audit.BookNamedBondRoutes
namespace Obligations.Audit.BookNamedBond
open Surety BookFill BookFill.ChargeTests Consistency Composition Paragraphs ParagraphSources
open BookReadings BookChronology BookSuretyPayment
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
variable {X : Type} (V : X → Type)
variable (t : BookReadings.Terms) (xs : Lawsuits String String)
  (o : Full (saleFields String String V)) (r : Route) (d : DemandFacts)
local notation "P" => reroute r d

theorem routeFit (ok : amounts _ o) :
    fits (bondItem P ordinary V) t xs sarbash o ↔ heard P ordinary = .ok 1500 := by
  constructor
  · rintro ⟨y,w,h⟩
    have a : o (.inl .credit) = (collectible P y.result).toOption.map (min 1000) :=
      h (.inl .credit) _ rfl
    have b : o (.inl .closing) = (collectible P y.result).toOption.map (fun d => d - min 1000 d) :=
      h (.inl .closing) _ rfl
    rw [ok.1,bond_result P ordinary w] at a
    rw [ok.2,bond_result P ordinary w] at b
    cases eq : heard P ordinary with
    | error err => rw [eq] at a;cases a
    | ok n =>
      rw [eq] at b
      change some 500 = some (n - min 1000 n) at b
      have e := Option.some.inj b
      rw [show n = 1500 by omega]
  intro eq
  obtain ⟨y,h⟩ := SuretyConsistency.surety_realizable _ (bond_clock P ordinary)
  have e := (bond_result P ordinary h).trans eq
  refine ⟨y,h,?_⟩
  change ParagraphFields.extendsReport o (bondLine P V y)
  rintro ((_ | _ | _ | _ | _ | _) | k) v hit
  all_goals first
    | exact ok.1.trans (Option.some.inj (by simpa only [bondLine,e] using hit))
    | exact ok.2.trans (Option.some.inj (by simpa only [bondLine,e] using hit))
    | cases hit

end Obligations.Audit.BookNamedBond
