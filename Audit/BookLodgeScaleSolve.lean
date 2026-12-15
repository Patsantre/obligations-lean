import Audit.BookLodgeScaleCheck
namespace Obligations.Audit.BookLodgeScale
open PaymentAllocation BookImpute BookSeller
open ClaimTransfer.Warranty (Recovery)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
open BookLodgeTrace Deposit BookLodging
open BookFill.ChargeTests (endDate)
open BookLodgeClaims
open PersonalLiquidationConsistency (Sequence)
open BookEarlySale (Edit junior priced decideAward)

variable (paid : Bool) (x : Claim) (part objected intact yes : Bool) (seq : Sequence)
variable (e : Edit) (cash k : Nat) (f : File) (p : Pair)
local notation "B" => amountsOf (net paid x)
local notation "J" => junior e cash
local notation "G" => solution paid x part objected intact yes seq e cash k f
local notation "I" => inspect paid x e cash k f

theorem scale105 (m : Nat) :
    (∃ s r, G p m s r) ↔ 0 < m ∧ ∃ d, I p = .ok d ∧ d ∣ m := by
  rw [feasible105]
  simp only [conditions,available,success]
  constructor
  · rintro ⟨pos,a,c,u,g,t,o,h,z,v⟩
    exact ⟨pos,_,⟨a,c,u,g,t,o,h,z,rfl⟩,v⟩
  rintro ⟨pos,d,⟨a,c,u,g,t,o,h,z,rfl⟩,v⟩
  exact ⟨pos,a,c,u,g,t,o,h,z,v⟩

theorem positive (d : Nat) (h : I p = .ok d) : 0 < d := by
  obtain ⟨_,_,_,_,_,o,_,_,rfl⟩ := (success ..).mp h
  exact factor_pos ..

theorem least105 (d : Nat) :
    I p = .ok d ↔ (∃ s r, G p d s r) ∧ ∀ m s r, G p m s r → d ≤ m := by
  constructor
  · intro h
    refine ⟨(scale105 ..).mpr ⟨positive _ _ _ _ _ _ _ _ h,d,h,Nat.dvd_refl _⟩,?_⟩
    intro m s r g
    obtain ⟨pos,n,a,v⟩ := (scale105 paid x part objected intact yes seq e cash k f p m).mp ⟨s,r,g⟩
    cases h.symm.trans a
    exact Nat.le_of_dvd pos v
  rintro ⟨ok,low⟩
  obtain ⟨pos,n,h,v⟩ := (scale105 ..).mp ok
  have le := Nat.le_of_dvd pos v
  obtain ⟨s,r,g⟩ := (scale105 paid x part objected intact yes seq e cash k f p n).mpr
    ⟨positive _ _ _ _ _ _ _ _ h,n,h,Nat.dvd_refl _⟩
  rw [Nat.le_antisymm (low n s r g) le]
  exact h

theorem failure105 :
    (∃ err, I p = .error err) ↔ ¬ ∃ m s r, G p m s r := by
  constructor
  · rintro ⟨err,h⟩ ⟨m,s,r,g⟩
    obtain ⟨_,d,a,_⟩ := (scale105 paid x part objected intact yes seq e cash k f p m).mp ⟨s,r,g⟩
    rw [h] at a
    contradiction
  intro none
  cases h : I p with
  | error err => exact ⟨err,rfl⟩
  | ok d => exact False.elim (none ⟨d,((least105 paid x part objected intact yes seq e cash k f p d).mp h).1⟩)

structure Answer where
  multiplier : Nat
  category : CaseStage
  result : Result

def solve : Option Answer := do
  let m ← (I p).toOption
  let s ← decideAward e cash k
  let r ← compute (rescale m f) p (units m B)
  return ⟨m,s,r⟩

local notation "S" => solve paid x e cash k f

theorem run105 (d : Nat) (s : CaseStage) (r : Result) :
    S p = some ⟨d,s,r⟩ ↔ I p = .ok d ∧ G p d s r := by
  constructor
  · unfold solve
    cases h : I p with
    | error => simp [Except.toOption]
    | ok m =>
      obtain ⟨t,u,g⟩ := ((least105 paid x part objected intact yes seq e cash k f p m).mp h).1
      obtain ⟨_,_,a,_,_,c⟩ := (refined105 ..).mp g
      have run := (compute_iff ..).mpr c
      simp only [Except.toOption]
      intro eq
      have same : Answer.mk m t u = ⟨d,s,r⟩ := by simpa [a,run] using eq
      cases same
      exact ⟨rfl,g⟩
  rintro ⟨h,g⟩
  obtain ⟨_,_,a,_,_,c⟩ := (refined105 ..).mp g
  simp [solve,h,a,(compute_iff ..).mpr c,Except.toOption]

theorem normalize105 (m : Nat) (s : CaseStage) (r : Result) (h : G p m s r) :
    ∃ d u, S p = some ⟨d,s,u⟩ ∧ d ∣ m ∧ convert m u = convert d r := by
  obtain ⟨_,d,eq,v⟩ := (scale105 paid x part objected intact yes seq e cash k f p m).mp ⟨s,r,h⟩
  obtain ⟨t,u,g⟩ := ((least105 paid x part objected intact yes seq e cash k f p d).mp eq).1
  obtain ⟨rfl,same⟩ := compare105 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ g h
  exact ⟨d,u,(run105 ..).mpr ⟨eq,g⟩,v,same⟩

end Obligations.Audit.BookLodgeScale
