import Audit.AllocationUses
import Audit.AllocationCharge
import Audit.CourtAwardRange

namespace Obligations.Audit.AllocationSecurity
open Consistency Composition Paragraphs AllocationSearch AllocationUses
open SuretyConsistency PenaltyConsistency CourtAwardRange
open GuaranteeResponseConsistency.Liability
variable {I H R : Type} [DecidableEq I]
variable (ids : List I) (total : Nat) (base : Bounds I) (i : I)

def band (l h : Nat) : Bounds I :=
  ⟨fun j => if j = i then l else base.low j,fun j => if j = i then h else base.high j⟩
def point (n : Nat) := band base i n n

theorem band_ok (m : i ∈ ids) (x : I → Nat) (fit : Fits ids base x) (l h : Nat) :
    Fits ids (band base i l h) x ↔ l ≤ x i ∧ x i ≤ h := by
  constructor
  · intro ok
    simpa [band] using ok i m
  · intro ok j n
    by_cases e : j = i
    · simpa [band,e] using ok
    · simpa [band,e] using fit j n

theorem point_ok (m : i ∈ ids) (x : I → Nat) (fit : Fits ids base x) (n : Nat) :
    Fits ids (point base i n) x ↔ x i = n := by
  rw [point,band_ok ids base i m x fit]
  omega

variable (a : Assessment H R)
section Filing
variable (p : Projection H R FilingBounds Unit)
def filing : Use I H R :=
  ⟨⟨.security,11⟩,PUnit.unit,p,fun _ => True,point base i⟩

def filed (b : FilingBounds) := band base i (min b.collectible b.lower)
  (min b.collectible (b.upper + b.concurrent))

theorem filing_ok (m : i ∈ ids) :
    Represents ids total base (filing base i p) a [filed base i (p a).history] := by
  intro x fit _
  simp only [List.mem_cons,List.not_mem_nil,or_false,exists_eq_left]
  rw [filed,band_ok ids base i m x fit]
  change (True → ∃ n, Witness filingModel (p a) n ∧ Fits ids (point base i n) x) ↔ _
  simp only [true_implies,point_ok ids base i m x fit]
  constructor
  · rintro ⟨n,w,e⟩
    rw [e]
    exact w.1
  · intro ok
    have allowed : filingModel.possible (p a) (x i) := ok
    refine ⟨x i,⟨allowed,?_⟩,rfl⟩
    intro _ _ f rule
    cases f with
    | exactAmount k => exact ((filing_unique _ _).mp rule).2 _ allowed
    | atLeast k => exact Nat.le_trans rule ok.1
    | atMost k => exact Nat.le_trans ok.2 rule
    | unresolved => trivial
end Filing

section Court
variable (p : Projection H R CourtHistory Penalty.MinimumUnitReading)
/-- В ведомости отражаются только определённые суммы. При пробеле
число проведённых единиц равно нулю, судебный исход остаётся none. -/
def courtUse : Use I H R :=
  ⟨⟨.security,4⟩,PUnit.unit,p,fun _ => True,fun n => point base i (n.getD 0)⟩
def range (b : Assessment CourtHistory Penalty.MinimumUnitReading) :=
  awards b.history.accrued.amount b.history.floor b.reading

def sanction (v : Awards) :=
  match v with
  | .openMinimum => point base i 0
  | .interval l h => band base i l h

theorem sanction_ok (m : i ∈ ids) (valid : court.admissible (p a)) :
    Represents ids total base (courtUse base i p) a [sanction base i (range (p a))] := by
  intro x fit _
  simp only [List.mem_cons,List.not_mem_nil,or_false,exists_eq_left]
  change (True → ∃ n, Witness court (p a) n ∧ Fits ids (point base i (n.getD 0)) x) ↔ _
  simp only [true_implies,← awards_exact (p a) valid,point_ok ids base i m x fit]
  unfold range
  cases awards (p a).history.accrued.amount (p a).history.floor (p a).reading with
  | openMinimum =>
    rw [sanction,point_ok ids base i m x fit]
    constructor
    · rintro ⟨_|n,h,e⟩
      · exact e
      · contradiction
    · exact fun e => ⟨none,trivial,e⟩
  | interval l h =>
    rw [sanction,band_ok ids base i m x fit]
    constructor
    · rintro ⟨_|n,ok,e⟩
      · contradiction
      · rw [e]; exact ok
    · exact fun ok => ⟨some (x i),ok,rfl⟩

theorem no_amount (m : i ∈ ids) (valid : court.admissible (p a))
    (gap : range (p a) = .openMinimum) (x : I → Nat) (fit : Fits ids base x)
    (n : Option Nat) (w : Witness court (p a) n) (link : Fits ids (point base i (n.getD 0)) x) :
    n = none ∧ x i = 0 := by
  have v := (awards_exact _ valid n).mpr w
  unfold range at gap
  rw [gap] at v
  cases n with
  | some => contradiction
  | none => exact ⟨rfl,(point_ok _ _ _ m x fit _).mp link⟩
end Court

section Loss
open IndependentGuarantee.BeneficiaryLiability GuaranteeLossConsistency
inductive Recipient where | bank | principal | surety
  deriving DecidableEq

def share (r : Recipient) (s : Shares) :=
  match r with
  | .bank => s.bank
  | .principal => s.principal
  | .surety => s.surety

def split (r : Recipient) (s : Shares) (loss n : Nat) : Shares :=
  match r with
  | .bank => ⟨n,min s.principal (loss-n),loss-n-min s.principal (loss-n)⟩
  | .principal => ⟨min s.bank (loss-n),n,loss-n-min s.bank (loss-n)⟩
  | .surety => ⟨min s.bank (loss-n),loss-n-min s.bank (loss-n),n⟩

theorem portion (r : Recipient) (s : Shares) (loss n : Nat) (bounded : loss ≤ s.total) :
    (∃ o, feasible s loss o ∧ share r o = n) ↔
      share r s - (s.total - loss) ≤ n ∧ n ≤ min (share r s) loss := by
  constructor
  · rintro ⟨o,ok,eq⟩
    cases r <;> simp only [feasible,share,Shares.total] at * <;> omega
  · intro ok
    refine ⟨split r s loss n,?_,by cases r <;> rfl⟩
    cases r <;> simp only [feasible,share,Shares.total,split] at * <;> omega

variable (p : Projection H R GuaranteeLossConsistency.History Unit) (r : Recipient)
def lossUse : Use I H R :=
  ⟨⟨.security,19⟩,PUnit.unit,p,fun _ => True,fun v => point base i (share r v)⟩

def portionRow (v : GuaranteeLossConsistency.History) :=
  match v.established with
  | some s => point base i (share r s)
  | none => band base i (share r v.pockets - (v.pockets.total - v.loss)) (min (share r v.pockets) v.loss)

theorem loss_ok (m : i ∈ ids) (valid : GuaranteeLossConsistency.model.admissible (p a)) :
    Represents ids total base (lossUse base i p r) a [portionRow base i r (p a).history] := by
  intro x fit _
  simp only [List.mem_cons,List.not_mem_nil,or_false,exists_eq_left]
  change (True → ∃ o, Witness GuaranteeLossConsistency.model (p a) o ∧
    Fits ids (point base i (share r o)) x) ↔ _
  simp only [true_implies,point_ok ids base i m x fit]
  unfold portionRow
  cases h : (p a).history.established with
  | some s =>
    rw [point_ok ids base i m x fit]
    constructor
    · rintro ⟨o,w,eq⟩
      rw [w.1.2 s h]
      exact eq
    · intro eq
      exact ⟨s,loss_witness _ valid s ⟨valid.2 _ h,fun v hv => Option.some.inj (hv.symm.trans h)⟩,eq⟩
  | none =>
    rw [band_ok ids base i m x fit,← portion r _ _ _ valid.1]
    constructor
    · rintro ⟨o,w,eq⟩
      exact ⟨o,w.1.1,eq.symm⟩
    · rintro ⟨o,feas,eq⟩
      exact ⟨o,loss_witness _ valid o ⟨feas,by simp [h]⟩,eq.symm⟩
end Loss

section Charge
variable (p : Projection H R Account Unit)
def chargeUse : Use I H R :=
  ⟨⟨.security,21⟩,PUnit.unit,p,fun _ => True,fun v => point base i v.2⟩

def balances (h : Account) :=
  (AllocationCharge.amounts h).map fun n => point base i (n - h.credited)

theorem charge_ok (m : i ∈ ids) :
    Represents ids total base (chargeUse base i p) a (balances base i (p a).history) := by
  intro x fit _
  change (True → ∃ v, Witness chargeModel (p a) v ∧ Fits ids (point base i v.2) x) ↔ _
  simp only [true_implies,balances,List.mem_map,point_ok ids base i m x fit]
  constructor
  · rintro ⟨⟨n,z⟩,w,eq⟩
    obtain ⟨mem,rfl⟩ := (AllocationCharge.members ..).mp w
    exact ⟨_,⟨n,mem,rfl⟩,(point_ok _ _ _ m x fit _).mpr eq⟩
  · rintro ⟨_,⟨n,mem,rfl⟩,f⟩
    exact ⟨(n,_),(AllocationCharge.members ..).mpr ⟨mem,rfl⟩,(point_ok _ _ _ m x fit _).mp f⟩
end Charge

end Obligations.Audit.AllocationSecurity
