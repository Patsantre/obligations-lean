import Audit.AllocationSecurity

namespace Obligations.Audit.AllocationSplit
open Consistency Composition AllocationSearch AllocationUses AllocationSecurity
open IndependentGuarantee.BeneficiaryLiability GuaranteeLossConsistency
open ReturnCapacity (sum)
variable {I H R : Type} [DecidableEq I]
variable (base : Bounds I) (i j k : I) (p : Projection H R History Unit)

def triple (v : Shares) := meet (point base i v.bank)
  (meet (point base j v.principal) (point base k v.surety))

def use : Use I H R :=
  ⟨⟨.security,19⟩,PUnit.unit,p,fun _ => True,triple base i j k⟩

def row (total : Nat) (h : History) : Bounds I :=
  if total = h.loss then
    match h.established with
    | some s => triple base i j k s
    | none => meet (band base i 0 h.pockets.bank)
        (meet (band base j 0 h.pockets.principal) (band base k 0 h.pockets.surety))
  else band base i 1 0

def read (x : I → Nat) : Shares := ⟨x i,x j,x k⟩

theorem triple_ok (x : I → Nat) (fit : Fits [i,j,k] base x) (v : Shares) :
    Fits [i,j,k] (triple base i j k v) x ↔ read i j k x = v := by
  cases v
  rw [triple,meet_iff,meet_iff,point_ok _ _ _ (by simp) _ fit,
    point_ok _ _ _ (by simp) _ fit,point_ok _ _ _ (by simp) _ fit]
  simp [read]

theorem represents (total : Nat) (a : Assessment H R)
    (valid : GuaranteeLossConsistency.model.admissible (p a)) :
    Represents [i,j,k] total base (use base i j k p) a [row base i j k total (p a).history] := by
  intro x fit bal
  have eq : (read i j k x).total = total := by simpa [sum,read,Shares.total,Nat.add_assoc] using bal
  simp only [List.mem_cons,List.not_mem_nil,or_false,exists_eq_left]
  change (True → ∃ v, Witness GuaranteeLossConsistency.model (p a) v ∧
    Fits [i,j,k] (triple base i j k v) x) ↔ _
  simp only [true_implies,triple_ok _ _ _ _ _ fit,exists_eq_right]
  rw [show (∃ v, Witness GuaranteeLossConsistency.model (p a) v ∧ read i j k x = v) ↔
      Witness GuaranteeLossConsistency.model (p a) (read i j k x) from
    ⟨fun ⟨_,w,e⟩ => e.symm ▸ w,fun w => ⟨_,w,rfl⟩⟩]
  unfold row
  split
  · rename_i loss
    have same := eq.trans loss
    cases h : (p a).history.established with
    | some v =>
      rw [triple_ok _ _ _ _ _ fit]
      constructor
      · exact fun w => (w.1.2 v h).symm
      · intro sameShare
        rw [sameShare]
        exact loss_witness _ valid v ⟨valid.2 _ h,fun u hu => Option.some.inj (hu.symm.trans h)⟩
    | none =>
      rw [meet_iff,meet_iff,band_ok _ _ _ (by simp) _ fit,
        band_ok _ _ _ (by simp) _ fit,band_ok _ _ _ (by simp) _ fit]
      constructor
      · intro w
        obtain ⟨_,u,v,z⟩ := w.1.1
        exact ⟨⟨Nat.zero_le _,u⟩,⟨Nat.zero_le _,v⟩,Nat.zero_le _,z⟩
      · intro limits
        exact loss_witness _ valid _ ⟨⟨same,limits.1.2,limits.2.1.2,limits.2.2.2⟩,by simp [h]⟩
  · rename_i diff
    rw [band_ok _ _ _ (by simp) _ fit]
    constructor
    · exact fun w => False.elim (diff (eq.symm.trans w.1.1.1))
    · intro bad
      omega

/-- Для одного убытка три отдельных проверки требуют собственного баланса
даже тогда, когда в общей ведомости есть другие требования. -/
theorem recombine (a : Assessment History Unit) (valid : GuaranteeLossConsistency.model.admissible a) (s : Shares) :
    Witness GuaranteeLossConsistency.model a s ↔ s.total = a.history.loss ∧
      ∀ r : Recipient, ∃ t, Witness GuaranteeLossConsistency.model a t ∧ share r t = share r s := by
  constructor
  · intro w
    exact ⟨w.1.1.1,fun _ => ⟨s,w,rfl⟩⟩
  rintro ⟨bal,each⟩
  obtain ⟨b,hb,eb⟩ := each .bank
  obtain ⟨q,hq,eq⟩ := each .principal
  obtain ⟨z,hz,ez⟩ := each .surety
  simp only [share] at eb eq ez
  apply loss_witness a valid
  refine ⟨⟨bal,eb ▸ hb.1.1.2.1,eq ▸ hq.1.1.2.2.1,ez ▸ hz.1.1.2.2.2⟩,?_⟩
  intro t ht
  rw [← hb.1.2 t ht] at eb
  rw [← hq.1.2 t ht] at eq
  rw [← hz.1.2 t ht] at ez
  cases s
  cases t
  simp_all only [Shares.mk.injEq, and_self]

theorem mixed :
    (∀ r : Recipient, ∃ t, feasible ⟨4,3,2⟩ 7 t ∧ share r t = share r ⟨4,3,2⟩) ∧
    ¬ feasible ⟨4,3,2⟩ 7 ⟨4,3,2⟩ := by
  constructor
  · intro r
    apply (portion r _ _ _ (by decide)).mpr
    cases r <;> decide
  · intro h
    exact absurd h.1 (by decide)

end Obligations.Audit.AllocationSplit
