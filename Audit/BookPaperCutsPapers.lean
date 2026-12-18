import Audit.BookPaperCutsTime
namespace Obligations.Audit.BookPaperCuts
open ClaimTransfer ClaimTransfer.Defences
open BookAssetCuts BookCessionPapers
open Surety (Moment)
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option quotPrecheck false

def doc : Requirement Nat := ⟨.document 11,[.original]⟩
def info : Requirement Nat := ⟨.information 12,[]⟩
abbrev Sheets := List (Handover Nat Nat)
def inventory (xs : Sheets) : Inventory Nat Nat :=
  {right := 101,deal := 91,requirements := [doc,info],handed := xs}
def sheet (n : Requirement Nat) (who : Nat) (t : Moment) : Handover Nat Nat :=
  {right := 101,deal := 91,material := n.material,fromParty := 2,toParty := who,
   form := some .original,coversContents := true,received := some t}
def original := sheet doc 4 (tick 7)
def message := sheet info 4 ⟨50,4⟩
def pending (xs : Sheets) :=
  ([doc,info].filter fun n => !xs.any (fun r => r.fulfils buy 2 n last)).map (duty firstStep)

theorem continued (b : Bool) :
    (paidChain b).adviceAt last = .ok finalAdvice ∧
    (paidChain b).stageFor 91 last = .ok (some firstStep) ∧
    ∀ xs : Sheets, (inventory xs).outstanding (paidChain b) last = .ok (pending xs) := by
  have first : ∀ x, target (chain b) last 91 = some x → agree (chain b) [wire 1] x := by
    intro x h
    have e : some (NextTransfer.mk buy none) = some x := h
    rw [← Option.some.inj e]
    rfl
  have endSame : unchanged (chain b) [wire 1] last := by
    intro xs h x eq
    have m : (chain b).movesThrough last =
        .ok [NextTransfer.mk buy none,NextTransfer.mk nextDeal none] := by cases b <;> rfl
    rw [m] at h
    cases h
    have e : some (NextTransfer.mk nextDeal none) = some x := eq
    rw [← Option.some.inj e]
    rfl
  obtain ⟨a,s,k⟩ := combined (chain b) [wire 1] last (inventory []) firstStep finalAdvice
    rfl (stages b).1 rfl rfl rfl (stages b).2.2.1 first endSame
  exact ⟨a,s,fun xs => k xs⟩

theorem cleared (b : Bool) (xs : Sheets) :
    (inventory xs).outstanding (paidChain b) last = .ok [] ↔
      xs.any (fun r => r.fulfils buy 2 doc last) = true ∧
      xs.any (fun r => r.fulfils buy 2 info last) = true := by
  rw [(continued b).2.2 xs]
  unfold pending
  cases h : xs.any (fun r => r.fulfils buy 2 doc last) <;>
    cases j : xs.any (fun r => r.fulfils buy 2 info last) <;> simp [List.filter,h,j]

theorem copies :
    pending [] = [duty firstStep doc,duty firstStep info] ∧
    pending [original,original] = [duty firstStep info] ∧
    pending [original,message] = [] ∧
    pending [sheet doc 5 (tick 7),message] = [duty firstStep doc] ∧
    pending [{original with form := some .copy},message] = [duty firstStep doc] ∧
    pending [original,sheet info 4 ⟨51,1⟩] = [duty firstStep info] := by
  repeat' first | apply And.intro | rfl

end Obligations.Audit.BookPaperCuts
