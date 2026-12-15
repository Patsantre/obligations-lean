import Audit.BookAccessoryCutsCertificate
namespace Obligations.Audit.BookAccessoryCuts
open Security BookAccessory PluralObligation
open BookMatrix (fill fill_spec plus minus)
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
variable {K P : Type} [DecidableEq K] {m n : Nat}

open BookLodgeTrace
variable (f : File) (face d : Nat)

def balance (t : Nat) := face - BookDepositCuts.amount f t

def exhausted := decide (f.lodged ≤ d ∧ balance f face f.lodged = 0)

theorem zeroExact :
    exhausted f face d = true ↔
    ∃ t, f.lodged ≤ t ∧ t ≤ d ∧ balance f face t = 0 := by
  rw [exhausted,decide_eq_true_eq]
  constructor
  · exact fun h => ⟨_,Nat.le_refl _,h⟩
  rintro ⟨t,lo,hi,z⟩
  refine ⟨Nat.le_trans lo hi,?_⟩
  have mono : BookDepositCuts.seen f.events f.lodged .refundDebtor = true →
      BookDepositCuts.seen f.events t .refundDebtor = true := by
    simp only [BookDepositCuts.seen,List.any_eq_true,decide_eq_true_eq]
    exact fun ⟨r,u,v,w⟩ => ⟨r,u,Nat.le_trans v lo,w⟩
  unfold balance BookDepositCuts.amount at z ⊢
  split at z <;> split <;> simp_all <;> omega

def disable (i : Instrument K) :=
  {i with effective := i.effective && decide (i.method = Method.independentGuarantee)}

def policy (s : Sources K m n) (lapse : Bool) : Sources K m n :=
  if lapse && exhausted f face d then
    {s with terms := fun i j => disable (s.terms i j)} else s

theorem disabled (p : Position K P) (i : Instrument K) :
    capacity p (disable i) = 0 := by
  by_cases g : i.method = .independentGuarantee
  · simp [capacity,disable,g,permitted]
  exact invalid p _ (by simp [disable,g])

theorem independent (p : Position K P) (i : Instrument K)
    (g : i.method = .independentGuarantee) :
    (disable i).backing p = i.backing p := by rw [show disable i = i by simp only [disable,decide_eq_true g,Bool.and_true] ]

variable (p : Position K P) (s : Sources K m n) (allowed : Nat)

theorem policyLimit (lapse : Bool) :
    limit p (policy f face d s lapse) allowed =
      if lapse && exhausted f face d then 0 else limit p s allowed := by
  unfold policy
  split
  · unfold limit budget ceiling
    simp [disabled,sumConstant]
  rfl

theorem difference :
    limit p (policy f face d s true) allowed ≠ limit p (policy f face d s false) allowed ↔
      (∃ t, f.lodged ≤ t ∧ t ≤ d ∧ balance f face t = 0) ∧
      0 < limit p s allowed := by
  rw [policyLimit,policyLimit,← zeroExact]
  cases exhausted f face d <;> simp <;> omega

theorem gain (q : BookLodging.Cash f.venue f.lodged) (ok : calculate f = some q)
    (h : f.lodged ≤ d) (pos : 0 < face) (within : f.principal ≤ face) :
    exhausted f face d = true ∧ 0 < balance f face d ↔
      f.principal = face ∧ ∃ k, (k,Deposit.Event.refundDebtor) ∈ f.events ∧ f.lodged < k ∧ k ≤ d := by
  rw [exhausted,decide_eq_true_eq,balance,balance]
  constructor
  · rintro ⟨⟨_,u⟩,v⟩
    unfold BookDepositCuts.amount at u v
    split at u
    · rename_i a
      split at v
      · omega
      rename_i b
      have r : BookDepositCuts.seen f.events d .refundDebtor = true :=
        Classical.byContradiction (fun w => b ⟨h,w⟩)
      obtain ⟨k,m,t⟩ := (BookDepositCuts.visible f q ok d _ (.inr rfl)).mp r
      exact ⟨by omega,k,((BookDepositCuts.exactLog f q ok).2 k _ (.inr rfl)).mp m,
        Nat.lt_of_not_ge fun le => a.2 ((BookDepositCuts.visible f q ok _ _ (.inr rfl)).mpr ⟨k,m,le⟩),t⟩
    omega
  rintro ⟨eq,k,m,lo,hi⟩
  have e (t) : BookDepositCuts.amount f t =
      if f.lodged ≤ t ∧ t < k then f.principal else 0 :=
    (BookDepositCuts.credit f q ok t).symm.trans (BookDepositCuts.restored f q ok k m t)
  simp [e,h,lo,Nat.not_lt_of_ge hi,eq,pos]

end Obligations.Audit.BookAccessoryCuts
