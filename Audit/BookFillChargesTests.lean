import Audit.BookFillChargesScope
import Audit.BookFillChargesCases
namespace Obligations.Audit.BookFill.ChargeTests
open Surety BookReadings BookSanctionTests BookChronology
open BookPaymentLiabilityTests (c)

open BookSuretyPayment (last)

def assessment (q : BookSanctions.Case String String) (n : Nat) (x : Option Nat) :=
  ∃ v, twelve pay q ⟨none,.prohibited⟩ [suit] 2000 100 c 2100 out cut 7 1000
    (fullRecord pay 2000 100 c 2100 n (extras q x v Tests.tail))

theorem exact_result (q : BookSanctions.Case String String) (ok : BookSanctions.valid q)
    (link : sameClaim pay q out) (n : Nat) (x : Option Nat) :
    assessment q n x ↔ n = 700 ∧ BookSanctions.allowed q x := by
  obtain ⟨run,before,after,_,_,pr,_⟩ := raw
  have base := linked pay q 2000 2100 out run before after (by rw [pr]; exact Nat.le_refl _) link
  unfold assessment
  rw [all_choices pay q ⟨none,.prohibited⟩ [suit] 2000 100 c 2100 out cut 7 1000 ok
    (by decide) (last pay out 2100 2000 run before after) Tests.tail n x,and_iff_right base]
  change ((700 ≤ n ∧ n ≤ 700) ∧ _) ↔ _
  rw [show (700 ≤ n ∧ n ≤ 700) ↔ n = 700 by omega]

theorem pending_range (n x : Nat) :
    assessment (ctx pending) n (some x) ↔ n = 700 ∧ 12 ≤ x ∧ x ≤ 39 := by
  rw [exact_result _ before ⟨rfl,rfl,rfl,by decide,by rfl⟩,BookSanctions.unfiled _ before rfl]
  rfl

theorem confirmed (n : Nat) (x : Option Nat) :
    assessment (ctx policy) n x ↔ n = 700 ∧ x = some 16 := by
  rw [exact_result _ checked raw.2.2.2.2.1,BookSanctions.filed _ checked (doc := doc 16) rfl rfl]
  rfl

theorem tiny_gap (x : Option Nat) :
    (assessment (ctx tiny) 700 x ↔ x = none) ∧
    (assessment alternate 700 x ↔ x = some 1) := by
  rw [exact_result _ tiny_ok ⟨rfl,rfl,rfl,by decide,by rfl⟩,
    exact_result _ alternate_ok ⟨rfl,rfl,rfl,by decide,by rfl⟩,
    BookSanctions.unfiled _ tiny_ok rfl,BookSanctions.unfiled _ alternate_ok rfl]
  cases x with
  | none => exact ⟨⟨fun _ => rfl,fun _ => ⟨rfl,trivial⟩⟩,⟨fun h => False.elim h.2,fun e => by contradiction⟩⟩
  | some n =>
    refine ⟨⟨fun h => False.elim h.2,fun e => by contradiction⟩,?_⟩
    change (700 = 700 ∧ 1 ≤ n ∧ n ≤ 1) ↔ some n = some 1
    simp only [Option.some.injEq]
    exact ⟨fun h => Nat.le_antisymm h.2.2 h.2.1,by rintro rfl; exact ⟨trivial,Nat.le_refl _,Nat.le_refl _⟩⟩

theorem cap_exact (n : Nat) (x : Option Nat) :
    (∃ v, twelve limited (ctx policy) ⟨none,.prohibited⟩ [suit] 1500 100 c 1500 cappedOut cut 7 500
      (fullRecord limited 1500 100 c 1500 n (extras (ctx policy) x v Tests.tail))) ↔
      n = 500 ∧ x = some 16 := by
  obtain ⟨run,before,after,_,link,pr,_⟩ := limited_run
  have base := linked limited _ 1500 1500 cappedOut run before after (by rw [pr]; decide) link
  rw [all_choices _ _ _ _ _ _ _ _ _ _ _ _ checked (by decide)
    (last limited cappedOut 1500 1500 run before after) Tests.tail n x,and_iff_right base,
    BookSanctions.filed _ checked (doc := doc 16) rfl rfl]
  change ((500 ≤ n ∧ n ≤ 500) ∧ _) ↔ _
  rw [show (500 ≤ n ∧ n ≤ 500) ↔ n = 500 by omega]
  rfl

end Obligations.Audit.BookFill.ChargeTests
