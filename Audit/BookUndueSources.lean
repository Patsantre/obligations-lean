import Audit.BookUndueReturn
namespace Obligations.Audit.BookUndue
open Formation BookCoincide
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable (t : Transfer) (p : Proof) (cut seen : Moment) (rows : List Row)
variable (os : FormationCheck.Sources String)

def recorded (n : Nat) :=
  FormationCheck.lookup os (origin t p).target = .ok (origin t p) ∧
  balance t p cut seen rows = .ok n

theorem recorded_exact (n : Nat) : recorded t p cut seen rows os n ↔
    FormationCheck.only os (origin t p).target (origin t p) ∧ settles t p cut seen rows n := by
  rw [recorded,FormationCheck.lookup_iff,balance_exact]

theorem one_record (q : Proof) (n m : Nat)
    (a : recorded t p cut seen rows os n) (b : recorded t q cut seen rows os m) :
    p.portion = q.portion ∧ n = m := by
  have eq := Except.ok.inj (a.1.symm.trans b.1)
  have amount : p.portion = q.portion := congrArg Origin.principal eq
  obtain ⟨_,rs,h,_,le⟩ := (balance_exact ..).mp a.2
  obtain ⟨_,ss,g,_,other⟩ := (balance_exact ..).mp b.2
  cases Except.ok.inj (h.symm.trans g)
  exact ⟨amount,by omega⟩

theorem competing (q : Proof) (n : Nat) (a : recorded t p cut seen rows os n)
    (m : origin t q ∈ os) : q.portion = p.portion := by
  have eq := ((recorded_exact ..).mp a).1.2.2 (origin t q) m rfl
  exact congrArg Origin.principal eq

theorem nonexistent (h : t.due = 0) (whole : p.portion = t.sent) :
    balance t p cut seen [] = .ok t.sent ↔
    t.recipient ≠ t.payer ∧ 0 < t.sent ∧ cut.before t.time = false ∧ seen.before cut = false ∧
    p.received.atTime seen = some true ∧ p.mistaken.atTime seen = some true ∧
    p.ungrounded.atTime seen = some true := by
  rw [balance_exact]
  have empty : through t cut [] = .ok [] := rfl
  simp [settles,admitted,empty,whole,surplus,h,total]

theorem limited (n : Nat) (ok : recorded t p cut seen rows os n) :
    Formation.established (origin t p) cut seen ∧
    n ≤ p.portion ∧ p.portion ≤ surplus t ∧ min t.sent t.due = t.due ∧
    faithful (claims t n) := by
  obtain ⟨⟨_,lt,le,a,b,c,_,d⟩,_,_,_,eq⟩ := (balance_exact ..).mp ok.2
  refine ⟨(Formation.exact ..).mp ((basis ..).mpr ⟨a,b,c,d⟩),by omega,le,?_,demand_safe ..⟩
  unfold surplus at le
  omega

end Obligations.Audit.BookUndue
