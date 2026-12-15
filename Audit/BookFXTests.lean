import Audit.BookFXTable
namespace Obligations.Audit.BookFX
open Consistency Composition

open CurrencyClause CurrencyPayment CurrencyConsistency BookCurrency

def rates : Evidence :=
  ⟨fun _ n => .centralBank (if n = 1 then ⟨14,6,by decide,by decide⟩ else .one),
    fun src _ n => if src = .byLaw ∧ n = 2 then .proven BookUseTests.ratio
      else .courtFoundInsufficient⟩

theorem scenarios :
    matchesCounter ⟨{},rates⟩ ∧
    ¬ matchesCounter ⟨{fixing := fun _ => 2},rates⟩ ∧
    matchesCounter ⟨⟨.byLaw,fun _ => 2⟩,rates⟩ ∧
    ¬ matchesCounter ⟨{source := .byLaw},rates⟩ := by
  refine ⟨⟨_,rfl,rfl⟩,?_,⟨_,rfl,rfl⟩,?_⟩
  · rintro ⟨r,h,e⟩
    change some Rate.one = some r at h
    cases Option.some.inj h
    exact absurd e (by unfold same; decide)
  rintro ⟨r,h,_⟩
  change none = some r at h
  contradiction

theorem readings :
    let v := terms {source := .byAgreement}
    applicable .sarbash v rates (.conventional "А") 1 = none ∧
    applicable .plenum54 v rates (.conventional "А") 1 = some ⟨14,6,by decide,by decide⟩ :=
  ⟨rfl,rfl⟩

theorem moving :
    let a : Balance := ⟨.whole 900,0⟩
    let b : Balance := ⟨⟨6000,7,by decide⟩,0⟩
    let c : Balance := ⟨⟨4500,7,by decide⟩,0⟩
    a.credit ⟨.rubles,BookUseTests.ratio,.exact⟩ ⟨.rubles,100⟩ = .ok b ∧
    b.credit ⟨.rubles,⟨14,3,by decide,by decide⟩,.exact⟩ ⟨.rubles,1000⟩ = .ok c ∧
    c.outstanding.quote ⟨14,3,by decide,by decide⟩ .exact = .ok 3000 :=
  ⟨rfl,rfl,rfl⟩

end Obligations.Audit.BookFX
