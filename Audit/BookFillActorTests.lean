import Audit.BookFillActorCases
namespace Obligations.Audit.BookFill.ChargeTests
open Surety BookReadings BookSanctionTests BookChronology PerformanceActors Consistency
open BookPaymentLiabilityTests (c)
open BookSuretyPayment (last)
local notation "Q" => ctx policy
variable (u : PerformerConsistency.History String String) (wrong : Bool)
  (i n : Nat) (x : Option Nat)

def actorCase :=
  ∃ z, sixteen pay Q ⟨none,.prohibited⟩ [suit] 2000 100 c 2100 out cut 7 1000 x i
    u (evidence wrong) none Tests.tail n z

theorem actor_exact :
    actorCase u wrong i n x ↔ connected Q u (evidence wrong) none ∧ n = 700 ∧ x = some 16 := by
  obtain ⟨run,first,second,_⟩ := raw
  have good := last pay out 2100 2000 run first second
  rw [← offset_confirmed i n x]
  unfold actorCase joint
  simp only [sixteen_exact _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ checked (by decide : 2000 ≤ 2100) good
    (fault_valid wrong),thirteen_exact _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ checked (by decide : 2000 ≤ 2100) good,
    exists_and_left]

theorem actors_preserve :
    (actorCase staff true i n x ↔ n = 700 ∧ x = some 16) ∧
    (actorCase delegate true i n x ↔ n = 700 ∧ x = some 16) := by
  rw [actor_exact,actor_exact,and_iff_right staff_link,and_iff_right delegate_link]
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem actors_reject :
    ¬actorCase special wrong i n x ∧ ¬actorCase u false i n x := by
  rw [actor_exact,actor_exact]
  exact ⟨fun h => wrong_party wrong h.1,fun h => excused u h.1⟩

def interruption (t : Moment) := evidence (t.day != 3) t

theorem middle_day :
    faultOK Q interruption none ∧ found Q interruption none = charged Q ∧
    (examined Q interruption none (found Q interruption none)).2 4 = (billed Q).2 4 ∧
    ∀ {X : Type} {V : X → Type} (o : BookSuretyPayment.Full (accountFields String String V)),
      ¬attribution Q ⟨none,.prohibited⟩ [suit] u interruption none o := by
  have good : faultOK Q interruption none := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  refine ⟨good,rfl,rfl,?_⟩
  intro X V o h
  have matchDays := ((actor_fit _ _ _ _ _ _ _ good).mp h).1.2
  have bad := ((daily ..).mp matchDays).2 3 (by decide) (by decide)
  change Penalty.Liability.excused = .liable at bad
  cases bad

end Obligations.Audit.BookFill.ChargeTests
