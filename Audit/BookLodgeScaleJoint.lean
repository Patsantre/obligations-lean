import Audit.BookLodgeScaleFile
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

def solution (m : Nat) (s : CaseStage) (r : Result) :=
  0 < m ∧ k ≤ 150 ∧
  ∃ due, joint paid x part objected intact yes seq e cash k s (some due) ∧
    due.duties "П" "Ф" (fun i n => (i,n)) = obligations (amountsOf due) ∧
    consistent (rescale m f) p (units m (amountsOf due)) r

local notation "G" => solution paid x part objected intact yes seq e cash k f p

theorem original105 (valid : k ≤ 150) (s : CaseStage) (r : Result) :
    G 1 s r ↔ joined paid x part objected intact yes seq e cash k f p s r := by
  have id (b : Amounts) : units 1 b = b := by cases b; simp [units]
  simp [solution,joined,valid,rescale,id]

theorem refined105 (m : Nat) (s : CaseStage) (r : Result) :
    G m s r ↔ 0 < m ∧ k ≤ 150 ∧ decideAward e cash k = some s ∧ J < 1000 ∧
      allowed paid x ∧ consistent (rescale m f) p (units m B) r := by
  unfold solution
  apply and_congr_right
  intro _
  apply and_congr_right
  intro valid
  simp only [seller105 paid x part objected intact yes seq e cash k valid]
  have active (h : decideAward e cash k = some s) :=
    present _ _ _ _ _ _ _ _ s ((BookEarlySale.credit105 part objected intact yes seq e cash k valid s).mp h)
  constructor
  · rintro ⟨due,⟨h,a⟩,_,u⟩
    split at a
    · contradiction
    rename_i neq
    rw [Option.some.inj a.2] at u
    exact ⟨h,(active h).mp neq,a.1,u⟩
  rintro ⟨h,live,ok,cs⟩
  exact ⟨net paid x,⟨h,by rw [if_neg ((active h).mpr live)]; exact ⟨ok,rfl⟩⟩,rfl,cs⟩

theorem compare105 (m n : Nat) (s t : CaseStage) (r u : Result)
    (h : G m s r) (a : G n t u) :
    s = t ∧ convert n r = convert m u := by
  obtain ⟨hm,_,hs,_,_,c⟩ := (refined105 ..).mp h
  obtain ⟨hn,_,ht,_,_,d⟩ := (refined105 ..).mp a
  exact ⟨Option.some.inj (hs.symm.trans ht),agree _ _ _ _ _ hm hn _ _ c d⟩

theorem once105 (m : Nat) (s t : CaseStage) (r u : Result)
    (h : G m s r) (a : G m t u) : s = t ∧ r = u := by
  obtain ⟨_,_,hs,_,_,c⟩ := (refined105 ..).mp h
  obtain ⟨_,_,ht,_,_,d⟩ := (refined105 ..).mp a
  exact ⟨Option.some.inj (hs.symm.trans ht),
    Option.some.inj (((compute_iff ..).mpr c).symm.trans ((compute_iff ..).mpr d))⟩

def conditions (m : Nat) :=
  0 < m ∧ k ≤ 150 ∧ priced e ∧ J < 1000 ∧ allowed paid x ∧ proper f ∧ available p B f.principal m

theorem feasible105 (m : Nat) :
    (∃ s r, G m s r) ↔ conditions paid x e cash k f p m := by
  simp only [refined105,conditions]
  constructor
  · rintro ⟨s,r,pos,valid,h,live,ok,g⟩
    have price := (BookEarlySale.unique105Award part objected intact yes seq e cash k valid).mp
    simp only [← BookEarlySale.credit105 part objected intact yes seq e cash k valid] at price
    exact ⟨pos,valid,price ⟨s,h,fun _ u => Option.some.inj (u.symm.trans h)⟩,live,ok,
      (criterion _ _ _ m pos).mp ⟨r,g⟩⟩
  rintro ⟨pos,valid,price,live,ok,g⟩
  obtain ⟨r,h⟩ := (criterion _ _ _ m pos).mpr g
  obtain ⟨s,a,_⟩ := (BookEarlySale.unique105Award part objected intact yes seq e cash k valid).mpr price
  exact ⟨s,r,pos,valid,(BookEarlySale.credit105 _ _ _ _ _ _ _ _ valid _).mpr a,live,ok,h⟩

end Obligations.Audit.BookLodgeScale
