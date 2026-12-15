import Audit.BookRefundExamples
namespace Obligations.Audit.BookRefund
open BookUndue BookPostings BookChronology BookFill
open PersonalLiquidationConsistency (Sequence)
variable (mode : BookCoercion.Reading) (part objected intact yes : Bool) (seq : Sequence)
  (delta : Int) (xs : Lawsuits String String)
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

variable (x e : Nat) (v : Option Nat) (p : Proof) (rs : List Row)
    (os : Sources) (n m : Nat) (cs : List Case) (ws : List Wire)

def heirCase : Case := ⟨payment x e v,p,rs,n⟩

def linked :=
  BookUndue.joined mode part objected intact yes seq delta xs x e v p rs os n m ∧
  backed (stamp 13) (stamp 13) os (heirCase x e v p rs n :: cs) ws

theorem joint105 :
    linked mode part objected intact yes seq delta xs x e v p rs os n m cs ws ↔
      (0 ≤ delta ∧ delta ≤ 30) ∧ sufficient e v ∧ m = 0 ∧
        audit (stamp 13) (stamp 13) os (heirCase x e v p rs n :: cs) ws = true := by
  rw [linked,BookUndue.joint105,audit_exact]
  constructor
  · rintro ⟨⟨b,h,z,_⟩,ok⟩
    exact ⟨b,h,z,ok⟩
  rintro ⟨b,h,z,ok⟩
  exact ⟨⟨b,h,z,(recorded_exact ..).mp (ok.2.2.1 _ (.head _)).1⟩,ok⟩

theorem witness105 (b : 0 ≤ delta ∧ delta ≤ 30) :
    linked mode part objected intact yes seq delta xs 110 15 (some 115) (proof 6)
      [refund 2] (catalog 6 6) 4 0 [second 2] [bank 4 0] := by
  rw [joint105]
  exact ⟨b,by simp [sufficient],rfl,rfl⟩

theorem impossible105 :
    ¬ linked mode part objected intact yes seq delta xs 110 15 (some 115) (proof 6)
      [refund 4] (catalog 6 6) 2 0 [second 4] [bank 4 0] := by
  intro h
  have bad := ((joint105 ..).mp h).2.2.2
  change false = true at bad
  contradiction

end Obligations.Audit.BookRefund
