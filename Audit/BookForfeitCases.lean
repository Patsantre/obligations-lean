import Audit.BookForfeitCombined
namespace Obligations.Audit.BookForfeit
open Penalty CurrencyClause
variable {K P : Type}

def proposal : Agreement String :=
  ⟨.notarized,.document,true,true,true,[("поставка",4),("аренда",1)],true,⟨5,0,none⟩⟩

theorem coverage :
    (clause proposal "поставка" 4).instrument.recognizes "поставка" .contract = true ∧
    (clause proposal "аренда" 1).instrument.recognizes "аренда" .contract = true ∧
    (clause proposal "аренда" 4).instrument.recognizes "аренда" .contract = false ∧
    (clause {proposal with debtorConsents := false} "поставка" 4).instrument.recognizes
      "поставка" .contract = false := by decide

theorem crossing_rates :
    select "поставка" .contract (some ⟨rate,true⟩) (some (clause proposal "поставка" 4)) =
      .error .incomparableTariffs ∧
    select "поставка" .contract (some ⟨rate,false⟩) (some (clause proposal "поставка" 4)) =
      .ok (some ⟨.statute,rate⟩) ∧
    (rate.scaledAt 100 < proposal.tariff.scaledAt 100 ∧
      proposal.tariff.scaledAt 1000 < rate.scaledAt 1000) := by
  exact ⟨rfl,rfl,by decide⟩

def raised : Claim :=
  ⟨{proposal with tariff := ⟨0,200,none⟩},4,some ⟨rate,true⟩,.increasedStatute,
    ⟨⟨0,200,none⟩,fun _ => .liable,[⟨⟨1,none⟩,1,58000⟩]⟩⟩

theorem raised_ok : matchesClaim raised := ⟨rfl,rfl⟩

theorem need_consent :
    ¬ matchesClaim {raised with agreement := {raised.agreement with creditorConsents := false}} := by
  intro h
  have a := h.1
  change false = true at a
  contradiction

end Obligations.Audit.BookForfeit
