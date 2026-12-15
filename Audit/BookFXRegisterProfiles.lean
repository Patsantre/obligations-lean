import Audit.BookFXRegisterShared
namespace Obligations.Audit.BookFXRegister
open CurrencyClause CurrencyPayment CurrencyConsistency
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

def proper (v : Version) :=
  v.sent = BookSite.location v.start v.atDay v.moves ∧
    v.sent.bank = v.transfer.creditorBank ∧ v.sent.office = v.transfer.creditorOffice
instance (v : Version) : Decidable (proper v) := by unfold proper; infer_instance

def localBank (v : Version) := v.transfer.payerBank = v.transfer.creditorBank
instance (v : Version) : Decidable (localBank v) := by unfold localBank; infer_instance

def onDate (r : Reading) (t : Terms) : Option Nat → Report
  | none => .notCredited
  | some d => .dated d (quote r t d)

theorem outside (v : Version) (h : ¬ proper v) :
    result v = (.wrongDestination,.wrongDestination) := by
  unfold proper at h
  simp [result,line,route,BookSiteRegister.routed,h]

theorem within (v : Version) (h : proper v) (b : localBank v) :
    result v = (.openDate (curve .sarbash v.terms v.window),
      onDate .plenum54 v.terms v.transfer.creditedToCreditorAccount) := by
  unfold proper at h
  obtain ⟨a,c⟩ := WireConsistency.withinBank_readings v.transfer b
  cases k : v.transfer.creditedToCreditorAccount <;>
    simp only [result,line,route,wireReading,BookSiteRegister.routed,if_pos h,a,c,k,onDate]

theorem between (v : Version) (h : proper v) (b : ¬ localBank v) :
    result v = (onDate .sarbash v.terms v.transfer.creditedToCreditorBank,
      onDate .plenum54 v.terms v.transfer.creditedToCreditorBank) := by
  unfold proper at h
  obtain ⟨a,c⟩ := WireConsistency.betweenBanks_agree v.transfer b
  cases k : v.transfer.creditedToCreditorBank <;>
    simp only [result,line,route,wireReading,BookSiteRegister.routed,if_pos h,a,c,k,onDate]

theorem diverge (v : Version) :
    (result v).1 ≠ (result v).2 ↔ proper v ∧
      (localBank v ∨ ∃ d, v.transfer.creditedToCreditorBank = some d ∧
        answer .sarbash v.terms d ≠ answer .plenum54 v.terms d) := by
  by_cases h : proper v
  · rw [and_iff_right h]
    by_cases b : localBank v
    · rw [within v h b]
      cases v.transfer.creditedToCreditorAccount <;> simp [onDate,b]
    rw [between v h b]
    cases v.transfer.creditedToCreditorBank <;>
      simp [onDate,b,answerExact,injective]
  simp [outside v h,h]

def conditional (a : Entry) (q : Option Quote) :=
  ∃ c, a.1 = .openDate c ∧ c.common = q

theorem conditionalExact (v : Version) (q : Option Quote) :
    conditional (result v) q ↔ proper v ∧ localBank v ∧
      constantQuote .sarbash v.terms v.window = q := by
  by_cases h : proper v
  · by_cases b : localBank v
    · simp [conditional,within v h b,h,b,curve]
    rw [between v h b]
    cases v.transfer.creditedToCreditorBank <;> simp [conditional,onDate,b]
  simp [conditional,outside v h,h]

theorem bridge (v : Version) (q : Quote) (d : Nat)
    (known : conditional (result v) (some q))
    (booked : v.transfer.creditedToCreditorAccount = some d)
    (mem : inside v.window d) :
    (result v).2 = .dated d q ↔ answer .sarbash v.terms d = answer .plenum54 v.terms d := by
  obtain ⟨h,b,k⟩ := (conditionalExact ..).mp known
  have z := (constantExact ..).mp k d mem
  rw [within v h b,booked,z,answerExact,injective]
  simp [onDate,eq_comm]

end Obligations.Audit.BookFXRegister
