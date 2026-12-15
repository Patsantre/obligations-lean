import Audit.BookCascadeIntegration
namespace Obligations.Audit.BookRefine
open BookCascade BookImpute
open BookRefund (numbers)
open BookApportion (Amounts distinct uniqueNames)
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def times (k : Nat) (b : Amounts) : Amounts := fun i => k*b i
def magnify (k : Nat) (s : Step) : Step := {s with wire := {s.wire with units := k*s.wire.units}}
def enlarge (k : Nat) (ss : List Step) := ss.map (magnify k)
def runAt (k : Nat) (ss : List Step) (b : Amounts) := result (enlarge k ss) (times k b)

theorem compose (k l : Nat) (b : Amounts) : times k (times l b) = times (k*l) b := by
  funext i
  simp [times,Nat.mul_assoc]

theorem twice (k l : Nat) (ss : List Step) : enlarge k (enlarge l ss) = enlarge (k*l) ss := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    change magnify k (magnify l s) :: enlarge k (enlarge l ss) = _ :: enlarge (k*l) ss
    rw [ih]
    simp [magnify,Nat.mul_assoc]

theorem valid (k : Nat) (ss : List Step) (h : wellFormed ss) : wellFormed (enlarge k ss) := by
  intro s m
  obtain ⟨t,a,rfl⟩ := List.mem_map.mp m
  exact h t a

theorem mass (k : Nat) (b : Amounts) (g : List String) :
    total (g.map (times k b)) = k*total (g.map b) := by
  induction g <;> simp_all [total,times,Nat.mul_add]

theorem product (k a b : Nat) : k*a*(k*b) = k*(k*(a*b)) := by
  simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]

theorem parts (k d u : Nat) (b x : Amounts) (g : List String)
    (h : scaled d u (g.map b) (g.map x)) :
    scaled (k*d) (k*u) (g.map (times k b)) (g.map (times k x)) := by
  induction g with
  | nil => trivial
  | cons i g ih =>
    refine ⟨Nat.mul_le_mul_left k h.1,?_,ih h.2.2⟩
    change k*x i*(k*d) = k*u*(k*b i)
    rw [product,product k u,h.2.1]

theorem preserve (k : Nat) (b : Amounts) (gs : Groups) (p : Nat) (x : Amounts)
    (h : lawful b gs p x) : lawful (times k b) gs (k*p) (times k x) := by
  refine ⟨?_,fun i m => by simp [times,h.2 i m]⟩
  have a := h.1
  clear h
  induction gs generalizing p with
  | nil => trivial
  | cons g gs ih =>
    simp only [view,List.map_cons,funded,mass,Nat.mul_min_mul_left,← Nat.mul_sub_left_distrib]
    exact ⟨parts _ _ _ _ _ _ a.1,ih _ a.2⟩

end Obligations.Audit.BookRefine
