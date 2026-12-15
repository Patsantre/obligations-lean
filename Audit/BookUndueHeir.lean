import Audit.BookUndueSources
namespace Obligations.Audit.BookUndue
open Formation BookCoincide
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

open BookPostings
variable (x e : Nat) (v : Option Nat) (p : Proof) (rows : List Row)
    (os : FormationCheck.Sources String)

def payment : Transfer :=
  let f := file x e v
  ⟨f.id,(line x).id,f.estate.heir,f.holder,(line x).time,
    (BookFill.estateInput f).ledger.debt.claim.quantity,(line x).amount⟩

def certified (n : Nat) := recorded (payment x e v) p
  (file x e v).estate.cut (file x e v).estate.known rows os n

def sufficient := ∀ k, v = some k → 100 + e ≤ k

theorem paid_more (n : Nat) (h : certified x e v p rows os n) :
    100 < x ∧ n ≤ p.portion ∧ p.portion ≤ x - 100 := by
  have proof := (recorded_exact ..).mp h
  have upper : p.portion ≤ x - 100 := proof.2.1.2.2.1
  have pos := proof.2.1.2.1
  exact ⟨by omega,(limited _ _ _ _ _ _ n h).2.1,upper⟩

theorem original_closed (n : Nat) (h : certified x e v p rows os n) (m : Nat) :
    BookPostings.fits x e v m ↔ sufficient e v ∧ m = 0 := by
  have lt := (paid_more _ _ _ _ _ _ _ h).1
  cases v <;> simp [BookPostings.fits,sufficient,spent,charged,Nat.min_eq_right (Nat.le_of_lt lt)] <;> omega

theorem reconcile (n : Nat) (h : certified x e v p rows os n) :
    ∃ rs, through (payment x e v) (file x e v).estate.cut rows = .ok rs ∧
      100 + total rs + n + (x-100-p.portion) = x := by
  obtain ⟨rs,read,eq,_,_⟩ := conserved _ _ _ _ _ _ h.2
  change min x 100 + total rs + n + (x-100-p.portion) = x at eq
  have lt := (paid_more _ _ _ _ _ _ _ h).1
  exact ⟨rs,read,by omega⟩

theorem no_double (n : Nat) (h : certified x e v p rows os n) (a : sufficient e v) :
    cash (file x e v) = .ok ⟨.passed,some ⟨11,0⟩,0,some 0,[]⟩ ∧
    claims (payment x e v) n = demand "Ц" "наследник" n := by
  have lt := (paid_more _ _ _ _ _ _ _ h).1
  have eq := (result_exact x e 0 v).mpr ((original_closed _ _ _ _ _ _ _ h 0).mpr ⟨a,rfl⟩)
  rw [eq]
  have zero : left x = 0 := by unfold left charged; omega
  unfold receipt
  rw [zero]
  exact ⟨rfl,rfl⟩

end Obligations.Audit.BookUndue
