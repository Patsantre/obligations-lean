import Audit.BookUndueTests
namespace Obligations.Audit.BookUndue
open BookPostings BookChronology BookFill
open PersonalLiquidationConsistency (Sequence)
variable (mode : BookCoercion.Reading) (part objected intact yes : Bool) (seq : Sequence)
  (delta : Int) (xs : Lawsuits String String)
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

variable (x e : Nat) (v : Option Nat) (p : Proof) (rs : List Row)
    (os : FormationCheck.Sources String) (n m : Nat)

def joined :=
  requested mode part objected intact yes seq delta xs x e m v ∧
  certified x e v p rs os n

theorem joint105 :
    joined mode part objected intact yes seq delta xs x e v p rs os n m ↔
    (0 ≤ delta ∧ delta ≤ 30) ∧ sufficient e v ∧ m = 0 ∧
      FormationCheck.only os (origin (payment x e v) p).target (origin (payment x e v) p) ∧
      settles (payment x e v) p (file x e v).estate.cut (file x e v).estate.known rs n := by
  rw [joined,BookPostings.exact105,← recorded_exact]
  constructor
  · rintro ⟨⟨b,ok⟩,h⟩
    obtain ⟨a,zero⟩ := (original_closed x e v p rs os n h m).mp ok
    exact ⟨b,a,zero,h⟩
  rintro ⟨b,a,zero,h⟩
  exact ⟨⟨b,(original_closed x e v p rs os n h m).mpr ⟨a,zero⟩⟩,h⟩

theorem distinct105 (q : Proof) (a b : Nat)
    (h : joined mode part objected intact yes seq delta xs x e v p rs os n m)
    (g : joined mode part objected intact yes seq delta xs x e v q rs os a b) :
    p.portion = q.portion ∧ n = a ∧ m = b := by
  obtain ⟨portion,rest⟩ := one_record _ _ _ _ _ _ _ _ _ h.2 g.2
  exact ⟨portion,rest,((joint105 ..).mp h).2.2.1.trans ((joint105 ..).mp g).2.2.1.symm⟩

theorem witness105 (bounds : 0 ≤ delta ∧ delta ≤ 30) :
    joined mode part objected intact yes seq delta xs 110 15 (some 115)
      (proof 6) [refund 2] [source] 4 0 := by
  exact ⟨(BookPostings.exact105 ..).mpr ⟨bounds,by unfold BookPostings.fits spent BookPostings.charged; decide⟩,sample⟩

end Obligations.Audit.BookUndue
