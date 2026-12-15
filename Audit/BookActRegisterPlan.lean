import Audit.BookActRegisterAuthority
namespace Obligations.Audit.BookActRegister
open UnilateralExercise UnilateralConsistency BookTerms
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

abbrev Plan := Option (Nat × Option Nat)
abbrev Answer := Bool × Option Nat

def atDay (p : Plan) (day : Nat) : Answer :=
  match p with
  | none => (false,some 0)
  | some (d,n) => if d ≤ day then (true,n) else (false,some 0)

def schedule (h : FileAct) (r : Reading) : Plan :=
  (h.agreement.effectiveDay h.notice).map fun d => (d,assessedFee h d r)

def answer (h : FileAct) (r : Reading) (day : Nat) : Answer :=
  (h.agreement.inEffect h.notice day,assessedFee h day r)

theorem scheduleExact (h : FileAct) (r : Reading) (day : Nat) :
    atDay (schedule h r) day = answer h r day := by
  cases e : h.agreement.effectiveDay h.notice with
  | none => cases r <;> simp [schedule,atDay,answer,assessedFee,Agreement.feeIncurred,Agreement.inEffect,e]
  | some d =>
    by_cases b : d ≤ day <;> cases r <;>
      simp [schedule,atDay,answer,assessedFee,Agreement.feeIncurred,Agreement.inEffect,e,b]

theorem identify (p q : Plan) : (∀ d, atDay p d = atDay q d) ↔ p = q := by
  refine ⟨fun k => ?_,by rintro rfl d; rfl⟩
  rcases p with _|⟨a,x⟩ <;> rcases q with _|⟨b,y⟩
  · rfl
  · simpa [atDay] using k b
  · simpa [atDay] using k a
  have u := k a
  have v := k b
  by_cases h : a ≤ b
  · by_cases i : b ≤ a
    · have e := Nat.le_antisymm h i
      subst b
      simpa [atDay] using u
    simp [atDay,i] at u
  simp [atDay,h] at v

theorem paidExact (x y : Answer) (paid : Nat) :
    (x.1,settle x.2 paid) = (y.1,settle y.2 paid) ↔ x = y := by
  refine ⟨?_,by rintro rfl; rfl⟩
  rcases x with ⟨a,_|n⟩ <;> rcases y with ⟨b,_|m⟩ <;>
    simp [settle]
  rintro e _u v _
  exact ⟨e,by omega⟩

theorem readingsExact (h : FileAct) :
    schedule h .sarbash ≠ schedule h .plenum54 ↔
    (∃ day, h.agreement.inEffect h.notice day = true) ∧ h.agreement.business = .both ∧
      (h.agreement.grant h.notice.act).agreedFee ≠ 0 ∧ exceptionApplies h = true := by
  constructor
  · intro diff
    cases e : h.agreement.effectiveDay h.notice with
    | none => simp [schedule,e] at diff
    | some d =>
      have neq : settle (assessedFee h d .sarbash) 0 ≠ settle (assessedFee h d .plenum54) 0 := by
        intro eq
        apply diff
        simp [schedule,e]
        exact congrArg Prod.snd ((paidExact (answer h .sarbash d) (answer h .plenum54 d) 0).mp
          (Prod.ext rfl eq))
      obtain ⟨on,rest⟩ := (readings h d 0).mp neq
      exact ⟨⟨d,on⟩,rest⟩
  rintro ⟨⟨day,on⟩,rest⟩ eq
  have k := (identify _ _).mpr eq day
  rw [scheduleExact,scheduleExact] at k
  exact (readings h day 0).mpr ⟨on,rest⟩ (congrArg (fun x : Answer => settle x.2 0) k)

end Obligations.Audit.BookActRegister
