import Audit.BookRobustCommon
namespace Obligations.Audit.BookRobust
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 512
open BookCoheir BookApportion BookCoincide
open StatutoryDebt (Holder HeirFact)
open ClaimTransfer.Statutory (Evidence)
open Surety (Moment)


variable (l : Ledger) (w : Window)
variable {f : BookCoheir.File} {currency : String} (check : f.scan currency = .ok l)

theorem ceiling_at (z : Nat) (c : l.compatible w z) :
    (balance l z).ceiling 0 = l.b.ceiling z - units l.rows := by
  obtain ⟨read,_,_,⟨_,_,ok⟩,_,_⟩ := (BookCoheir.File.scan_exact ..).mp check
  have valid := BookCoheir.File.valid _ _ read
  have eq := remaining _ _ _ valid c.2
  rw [(booked _ valid _ _ _ ok).1] at eq
  unfold balance
  omega

variable {r : Window} (report : l.interval w = some r)

theorem edges : l.compatible w (high l w) ∧ l.compatible w w.lo ∧
    r.lo = (balance l (high l w)).ceiling 0 ∧ r.hi = (balance l w.lo).ceiling 0 := by
  simp only [Ledger.interval] at report
  split at report
  · rename_i le
    cases report
    have a := (possible_at _ _ _ check w (high l w)).mpr ⟨le,Nat.le_refl _⟩
    have b := (possible_at _ _ _ check w w.lo).mpr ⟨Nat.le_refl _,le⟩
    exact ⟨a,b,(ceiling_at l w check _ a).symm,(ceiling_at l w check _ b).symm⟩
  contradiction

theorem common_total (n : Nat) :
    (∃ y, common l w y ∧ sum y l.b.others = n) ↔ n ≤ r.lo := by
  obtain ⟨a,_,lo,_⟩ := edges l w check report
  rw [lo,← total_at l w check _ n a]
  simp only [always l w check,a,true_and]

theorem possible_total (n : Nat) :
    (∃ y, possible l w y ∧ sum y l.b.others = n) ↔ n ≤ r.hi := by
  obtain ⟨_,b,_,hi⟩ := edges l w check report
  rw [hi,← total_at l w check _ n b]
  simp only [sometimes l w check,b,true_and]

def simultaneous (y : Amounts) := common l w y ∧
  ∀ z, l.compatible w z → ∀ u, accepts l z u → sum u l.b.others ≤ sum y l.b.others

theorem one_plan : (∃ y, simultaneous l w y) ↔ r.lo = r.hi := by
  constructor
  · rintro ⟨y,c,top⟩
    have low := (common_total l w check report _).mp ⟨y,c,rfl⟩
    obtain ⟨a,use⟩ := (always l w check y).mp c
    have highLe := (possible_total l w check report _).mp ⟨y,⟨_,a,use⟩,rfl⟩
    obtain ⟨u,⟨z,h,p⟩,e⟩ := (possible_total l w check report _).mpr (Nat.le_refl _)
    have up := top z h u p
    obtain ⟨v,b,vv⟩ := (common_total l w check report _).mpr (Nat.le_refl _)
    have last := top _ a v (b.2 _ a)
    omega
  intro eq
  obtain ⟨y,c,e⟩ := (common_total l w check report _).mpr (Nat.le_refl _)
  refine ⟨y,c,fun z h u p => ?_⟩
  rw [e,eq]
  exact (possible_total l w check report _).mp ⟨u,⟨z,h,p⟩,rfl⟩

end Obligations.Audit.BookRobust
