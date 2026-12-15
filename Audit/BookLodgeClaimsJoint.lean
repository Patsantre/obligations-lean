import Audit.BookLodgeClaimsFile
namespace Obligations.Audit.BookLodgeClaims
open PaymentAllocation BookImpute BookSeller
open ClaimTransfer.Warranty (Recovery)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
open BookLodgeTrace Deposit BookLodging
open BookFill.ChargeTests (endDate)
open PersonalLiquidationConsistency (Sequence)
open BookEarlySale (Edit junior priced decideAward)
abbrev CaseStage := BookEarlySale.Stage

variable (paid : Bool) (x : Claim) (part objected intact yes : Bool) (seq : Sequence)
variable (e : Edit) (cash k : Nat) (f : File) (p : Pair)
local notation "B" => amountsOf (net paid x)
local notation "J" => junior e cash

def joined (s : CaseStage) (r : Result) :=
  ∃ due, joint paid x part objected intact yes seq e cash k s (some due) ∧
    due.duties "П" "Ф" (fun i n => (i,n)) = obligations (amountsOf due) ∧
    consistent f p (amountsOf due) r

local notation "G" => joined paid x part objected intact yes seq e cash k f
local notation "A" => BookEarlySale.supportedAward part objected intact yes seq e cash k

theorem present (s : CaseStage) (h : A s) :
    s ≠ .absent ↔ J < 1000 := by
  have a := h.2
  by_cases eq : s = .absent
  · rw [if_pos eq,BookEarlySale.document_iff] at a
    simp [eq,a]
  rw [if_neg eq] at a
  exact ⟨fun _ => (BookEarlySale.document_iff ..).mp a.2.1,fun _ => eq⟩

theorem combined105 (valid : k ≤ 150) (s : CaseStage) (r : Result) :
    G p s r ↔ decideAward e cash k = some s ∧ J < 1000 ∧ allowed paid x ∧
      compute f p B = some r := by
  unfold joined
  simp only [seller105 paid x part objected intact yes seq e cash k valid,compute_iff]
  constructor
  · rintro ⟨due,⟨h,ok⟩,_,endState⟩
    have a := (BookEarlySale.credit105 part objected intact yes seq e cash k valid s).mp h
    split at ok
    · contradiction
    rename_i neq
    rw [Option.some.inj ok.2] at endState
    exact ⟨h,(present _ _ _ _ _ _ _ _ _ a).mp neq,ok.1,endState⟩
  rintro ⟨h,live,ok,cs⟩
  have a := (BookEarlySale.credit105 part objected intact yes seq e cash k valid s).mp h
  have neq := (present _ _ _ _ _ _ _ _ _ a).mpr live
  exact ⟨net paid x,⟨h,by rw [if_neg neq]; exact ⟨ok,rfl⟩⟩,rfl,cs⟩

theorem unique105 (valid : k ≤ 150) :
    (∃ s r, G p s r ∧ ∀ t u, G p t u → t = s ∧ u = r) ↔
      priced e ∧ J < 1000 ∧ allowed paid x ∧ admissible f p B := by
  simp only [combined105 _ _ _ _ _ _ _ _ _ _ _ _ valid]
  constructor
  · rintro ⟨s,r,⟨award,live,ok,run⟩,_⟩
    have price := (BookEarlySale.unique105Award part objected intact yes seq e cash k valid).mp
    simp only [← BookEarlySale.credit105 part objected intact yes seq e cash k valid] at price
    exact ⟨price ⟨s,award,fun _ h => Option.some.inj (h.symm.trans award)⟩,
      live,ok,(canCompute ..).mp ⟨r,(compute_iff ..).mp run⟩⟩
  rintro ⟨price,live,ok,ready⟩
  obtain ⟨r,cs⟩ := (canCompute ..).mpr ready
  obtain ⟨s,a,_⟩ := (BookEarlySale.unique105Award part objected intact yes seq e cash k valid).mpr price
  have h := (BookEarlySale.credit105 _ _ _ _ _ _ _ _ valid _).mpr a
  have run := (compute_iff ..).mpr cs
  exact ⟨s,r,⟨h,live,ok,run⟩,fun _ _ w =>
    ⟨Option.some.inj (w.1.symm.trans h),Option.some.inj (w.2.2.2.symm.trans run)⟩⟩

theorem unknown105 (s : CaseStage) (r : Result) :
    ((∃ i, i ≤ 150 ∧ joined paid x part objected intact yes seq e cash i f p s r) ↔
      (BookEarlySale.queryAward e cash s).1 = true ∧ J < 1000 ∧ allowed paid x ∧ compute f p B = some r) ∧
    ((∀ i, i ≤ 150 → joined paid x part objected intact yes seq e cash i f p s r) ↔
      (BookEarlySale.queryAward e cash s).2 = true ∧ J < 1000 ∧ allowed paid x ∧ compute f p B = some r) := by
  obtain ⟨may,must⟩ := BookEarlySale.unknown105 part objected intact yes seq e cash s
  rw [may,must]
  have eq (i : Nat) (hi : i ≤ 150) :
      joined paid x part objected intact yes seq e cash i f p s r ↔
      BookEarlySale.supportedAward part objected intact yes seq e cash i s ∧
      J < 1000 ∧ allowed paid x ∧ compute f p B = some r := by
    rw [combined105 _ _ _ _ _ _ _ _ _ _ _ _ hi, BookEarlySale.credit105 _ _ _ _ _ _ _ _ hi]
  constructor
  · constructor
    · rintro ⟨i,hi,h⟩
      obtain ⟨a,b⟩ := (eq i hi).mp h
      exact ⟨⟨i,hi,a⟩,b⟩
    rintro ⟨⟨i,hi,a⟩,b⟩
    exact ⟨i,hi,(eq i hi).mpr ⟨a,b⟩⟩
  constructor
  · intro h
    exact ⟨fun i hi => ((eq i hi).mp (h i hi)).1,((eq 0 (by decide)).mp (h 0 (by decide))).2⟩
  exact fun h i hi => (eq i hi).mpr ⟨h.1 i hi,h.2⟩

end Obligations.Audit.BookLodgeClaims
