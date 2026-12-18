import Audit.BookIncomingCutsShared
namespace Obligations.Audit.BookIncomingCuts
open DebtAssumption BookPaperCuts BookRiskCuts
open BookAssetCuts (last)
open BookPriceCuts (debt)
open BookAssentCuts (Item)
open Surety (Moment)
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option quotPrecheck false
open PersonalLiquidationConsistency (Sequence)
variable (part objected intact yes : Bool) (seq : Sequence)
variable (law e p prior mine : Bool) (q n remaining unused : Nat)

local notation "At" => BookIncomingCuts.shared part objected intact yes seq law

theorem examples105 :
    At false false prior true 3 2 0 2 ∧ At false false prior false 3 2 1 3 ∧
    ¬ At false false prior false 3 2 0 2 ∧ At false true prior true 3 2 0 3 ∧
    At true false prior true 3 2 0 3 ∧ At true true prior false 3 2 0 3 := by
  simp only [← BookIncomingCuts.decision105]
  decide

theorem distinguish105 (h : At e p prior mine q n remaining unused) :
    (At e p (!prior) (!mine) q n remaining unused ↔
     e = true ∨ p = true ∨ q = 0 ∨ n = 0) := by
  simp only [← BookIncomingCuts.decision105,BookIncomingCuts.accept,decide_eq_true_eq] at h ⊢
  cases e <;> cases p <;> cases mine <;> simp [debt] at h ⊢ <;>
    (try split at *) <;> omega

theorem boundary105 (f : ClaimTransfer.Formality.FileFacts Nat Nat) :
    (BookIncomingCuts.accept e p mine q n remaining unused = true ↔ At e p prior mine q n remaining unused) ∧
    (At e p prior mine q n remaining unused →
      (At e p (!prior) (!mine) q n remaining unused ↔
        e = true ∨ p = true ∨ q = 0 ∨ n = 0)) ∧
    (read (file e p false) ⟨50,0⟩).map (fun v => v.2.1) =
      (BookIncoming.pair 4 6 3).1.map Decision.finding ∧
    (read (file e p true) ⟨50,0⟩).map (fun v => v.2.1) =
      (BookIncoming.pair 4 6 3).2.map Decision.finding ∧
    read (documented e p prior .oral) last =
      .ok (debt e p,.form .invalid,.originalOnly,none) ∧
    BookDebtForm.a.decide (BookDebtForm.caseFile f) BookDebtForm.cut BookDebtForm.cut =
      BookDebtForm.viaCession f ∧
    mode .ordinary = .ok (.transferred,.solidary) ∧
    mode .release = .ok (.transferred,.replacement) ∧
    mode .subsidiary = .ok (.transferred,.subsidiary) := by
  rw [(cuts e p false).1,(cuts e p true).1,BookIncoming.pending.1,BookIncoming.pending.2.1]
  exact ⟨BookIncomingCuts.decision105 ..,distinguish105 part objected intact yes seq law e p prior mine q n remaining unused,
    rfl,rfl,(forms e p prior).2,BookDebtForm.referral f,modes⟩

end Obligations.Audit.BookIncomingCuts
