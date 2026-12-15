import Audit.BookSiteRegisterShared
namespace Obligations.Audit.BookSiteRegister
open PlaceOfPerformance BookSite
open PerformanceCosts (Role)
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
open BankPayment WireConsistency
abbrev Endpoint := Destination Nat Nat Nat

def offices : List (Move Endpoint) → List (Move Nat)
  | [] => []
  | m::ms =>
    if h : m.change.destination.office = m.old.office then offices ms
    else ⟨m.old.office,⟨m.change.destination.office,h,m.change.effectiveDay,m.change.causedBy⟩,
      m.notice,m.extra⟩ :: offices ms

def retained : List (Move Endpoint) → List (Move Endpoint)
  | [] => []
  | m::ms => if m.change.destination.office = m.old.office then m :: retained ms else retained ms

theorem splitBill (ms : List (Move Endpoint)) (d : Nat) (role : Role) :
    charge role d ms = charge role d (offices ms) + charge role d (retained ms) := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    by_cases e : m.change.destination.office = m.old.office
    · simp [charge,offices,retained,e]; omega
    simp [charge,offices,retained,e]; omega

theorem weaken {L : Type} (p : L) (t u : Nat) (ms : List (Move L))
    (le : t ≤ u) (a : chain p u ms) : chain p t ms := by
  cases ms with
  | nil => trivial
  | cons m ms => exact ⟨a.1,Nat.le_trans le a.2.1,a.2.2⟩

theorem project (p : Endpoint) (t : Nat) (ms : List (Move Endpoint)) (a : chain p t ms) :
    chain p.office t (offices ms) ∧
    ∀ d, location p.office d (offices ms) = (location p d ms).office := by
  induction ms generalizing p t with
  | nil => exact ⟨trivial,fun _ => rfl⟩
  | cons m ms ih =>
    obtain ⟨rfl,le,tail⟩ := a
    obtain ⟨ord,eq⟩ := ih _ _ tail
    by_cases e : m.change.destination.office = m.old.office
    · rw [offices,dif_pos e]
      rw [← e]
      refine ⟨weaken _ _ _ _ (by omega) ord,?_⟩
      intro d
      rw [eq,location]
      split
      · rfl
      rw [(before _ _ _ _ tail (by omega)).1,e]
    rw [offices,dif_neg e]
    refine ⟨⟨rfl,le,ord⟩,?_⟩
    intro d
    simp only [location,eq]
    split <;> rfl

def routed (p : Endpoint) (ms : List (Move Endpoint)) (d : Nat) (sent : Endpoint)
    (w : Wire Nat Nat) (r : Reading) : Option (Option (Option Nat)) :=
  if sent = location p d ms ∧ sent.bank = w.creditorBank ∧ sent.office = w.creditorOffice
    then some (legalDay w r) else none

theorem singleRoute (m : Move Endpoint) (d : Nat) (sent : Endpoint) (w : Wire Nat Nat) (r : Reading) :
    routed m.old [m] d sent w r = guardedDay m d sent w r := by
  simp [routed,guardedDay,current,single]

theorem readingGap (p : Endpoint) (ms : List (Move Endpoint)) (d : Nat) (sent : Endpoint)
    (w : Wire Nat Nat) :
    routed p ms d sent w .sarbash ≠ routed p ms d sent w .plenum54 ↔
      sent = location p d ms ∧ sent.bank = w.creditorBank ∧ sent.office = w.creditorOffice ∧
      w.payerBank = w.creditorBank := by
  by_cases e : w.payerBank = w.creditorBank
  · obtain ⟨a,b⟩ := withinBank_readings w e
    simp [routed,a,b,e]
    split <;> rename_i h <;> simp [h]
    rw [← h.1]
    exact h.2
  obtain ⟨a,b⟩ := betweenBanks_agree w e
  simp [routed,a,b,e]

end Obligations.Audit.BookSiteRegister
