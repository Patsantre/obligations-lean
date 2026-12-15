import Audit.BookRobustBounds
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

def demands (b : Budget) := claims b 0 b.others
def covered (b : Budget) (i : String) (n : Nat) :=
  n = 0 ∨ ∃ m, n ≤ m ∧ exactRights (demands b) ⟨b.creditor,i,.perform m⟩

theorem covered_at (b : Budget) (h : b.valid) (i : String) (n : Nat) :
    covered b i n ↔ n = 0 ∨ i ∈ b.others ∧ n ≤ b.individual 0 i := by
  simp only [covered,demands,claim_at,Content.perform.injEq]
  constructor
  · rintro (e|⟨m,le,j,mem,_,_,_,rfl,eq⟩)
    · exact .inl e
    exact .inr ⟨mem,by omega⟩
  rintro (e|⟨mem,le⟩)
  · exact .inl e
  by_cases e : n = 0
  · exact .inl e
  exact .inr ⟨_,le,i,mem,fun eq => h.2.1 (eq ▸ mem),by omega,trivial,rfl,rfl⟩

theorem simultaneous_rights (b : Budget) (h : b.valid) (y : Amounts) :
    b.collects 0 y ↔ (∀ i, covered b i (y i)) ∧ sum y b.others ≤ b.ceiling 0 := by
  simp only [covered_at b h]
  constructor
  · intro p
    obtain ⟨_,cap,each⟩ := limits b h _ _ p
    refine ⟨fun i => ?_,cap⟩
    by_cases m : i ∈ b.others
    · exact .inr ⟨m,each i m⟩
    exact .inl (p.2.2.1 i m)
  rintro ⟨each,cap⟩
  refine ⟨Nat.zero_le _,?_,?_,Nat.le_trans cap (Nat.min_le_left ..)⟩
  · intro i _
    rcases each i with zero|⟨_,le⟩
    · omega
    exact Nat.le_trans le (Nat.min_le_right ..)
  intro i out
  exact (each i).resolve_right fun p => out p.1

variable {r : Window} (report : l.interval w = some r)
def listAtRisk := balance l (high l w)

theorem common_rights (y : Amounts) :
    common l w y ↔ (∀ i, covered (listAtRisk l w) i (y i)) ∧ sum y l.b.others ≤ r.lo := by
  obtain ⟨a,_,lo,_⟩ := edges l w check report
  rw [always l w check,and_iff_right a,lo]
  exact (sequence _ _ _ a.2 y).symm.trans (simultaneous_rights _ (valid_at l w check _ a) y)

theorem individual_common (i : String) (n : Nat) :
    (∃ y, common l w y ∧ y i = n) ↔ covered (listAtRisk l w) i n := by
  obtain ⟨a,_,_,_⟩ := edges l w check report
  have h : (listAtRisk l w).valid := valid_at l w check _ a
  constructor
  · rintro ⟨y,p,rfl⟩
    exact ((common_rights l w check report y).mp p).1 i
  intro ok
  rw [covered_at _ h] at ok
  rw [show (∃ y, common l w y ∧ y i = n) ↔
      (∃ y, (listAtRisk l w).collects 0 y ∧ y i = n) by
        simp only [always l w check,a,true_and,listAtRisk,balance,sequence _ _ _ a.2,accepts]]
  rcases ok with e|⟨mem,le⟩
  · subst n
    refine ⟨fun _ => 0,⟨Nat.zero_le _,fun _ _ => Nat.zero_le _,fun _ _ => rfl,?_⟩,rfl⟩
    have emp (ks) : sum (fun _ => 0) ks = 0 := by induction ks <;> simp_all [sum]
    rw [emp]; exact Nat.zero_le _
  exact (individual_exact _ h _ (Nat.zero_le _) _ mem _).mpr le

end Obligations.Audit.BookRobust
