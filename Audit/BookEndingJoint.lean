import Audit.BookEndingBalance
import Audit.PersonalLiquidationConsistency

namespace Obligations.Audit.BookEnding
open Discharge
open ClaimTransfer.Statutory (Evidence)
open Surety (Moment)
variable {P : Type} [DecidableEq P]

open Consistency

structure File (P : Type) where
  book : Book String P
  death : Death.Event P
  bond : Death.Bond P
  registry : Liquidation.Registry P
  ordinary : Evidence

variable (a : Assessment (File P) Unit)

def read (deathFirst : Bool) (n : Nat) :=
  let f := a.history
  let d := fun b => f.death.personalBook f.bond b a.cut a.knownThrough
  let l := fun b => f.registry.ordinaryDebt f.bond.key b f.ordinary a.cut a.knownThrough
  ∃ mid out, (if deathFirst then d f.book = .ok mid ∧ l mid = .ok out
    else l f.book = .ok mid ∧ d mid = .ok out) ∧
    out.remaining f.bond.key a.cut a.knownThrough = .ok n

def expected (n : Nat) :=
  let f := a.history
  let active := f.death.status f.bond a.cut a.knownThrough = .ok .personallyEnded ∨
    f.registry.ended a.cut a.knownThrough = .ok true
  (active ∧ n = 0) ∨ (¬active ∧
    ((f.book.throughDate a.cut).throughDate a.cut).remaining f.bond.key a.cut a.knownThrough = .ok n)

theorem canonical (order : Bool) (n : Nat) (ok : read a order n) : expected a n := by
  obtain ⟨mid,out,steps,value⟩ := ok
  let f := a.history
  by_cases death : f.death.status f.bond a.cut a.knownThrough = .ok .personallyEnded
  · obtain ⟨clock,proved,personalProof⟩ := deathFacts _ _ _ _ death
    have mem : deathRow f.death f.bond ∈ out.records := by
      cases order <;> simp only [if_true,Bool.false_eq_true,if_false] at steps
      · exact (personal _ _ _ _ _ _ steps.2 _).mpr (.inl ⟨death,rfl⟩)
      · exact (liquidated _ _ _ _ _ _ _ steps.2 _).mpr (.inr
          ((personal _ _ _ _ _ _ steps.1 _).mpr (.inl ⟨death,rfl⟩)))
    refine Or.inl ⟨.inl death,covered out _ _ _ mem rfl clock ?_ n value⟩
    simp [deathRow,Ground.applies,personalProof,proved,Delay.together]
  by_cases ended : f.registry.ended a.cut a.knownThrough = .ok true
  · obtain ⟨clock,proved⟩ := endFacts _ _ _ ended
    have facts : f.ordinary.atTime a.knownThrough = some true ∧
        endRow f.registry f.bond.key f.ordinary ∈ out.records := by
      cases order <;> simp only [if_true,Bool.false_eq_true,if_false] at steps
      · exact ⟨noSuccessor _ _ _ _ _ _ _ ended steps.1,
          (personal _ _ _ _ _ _ steps.2 _).mpr (.inr
            ((liquidated _ _ _ _ _ _ _ steps.1 _).mpr (.inl ⟨ended,rfl⟩)))⟩
      · exact ⟨noSuccessor _ _ _ _ _ _ _ ended steps.2,
          (liquidated _ _ _ _ _ _ _ steps.2 _).mpr (.inl ⟨ended,rfl⟩)⟩
    refine Or.inl ⟨.inr ended,covered out _ _ _ facts.2 rfl clock ?_ n value⟩
    simp [endRow,Ground.applies,facts.1,proved,Delay.together]
  refine Or.inr ⟨fun h => h.elim death ended,?_⟩
  cases order <;> simp only [if_true,Bool.false_eq_true,if_false] at steps
  · rw [inactiveDeath _ _ _ _ _ _ steps.2 death,inactiveEnd _ _ _ _ _ _ _ steps.1 ended] at value
    exact value
  · rw [inactiveEnd _ _ _ _ _ _ _ steps.2 ended,inactiveDeath _ _ _ _ _ _ steps.1 death] at value
    exact value

theorem unique (i j : Bool) (m n : Nat) (left : read a i m) (right : read a j n) : m = n := by
  rcases canonical a i m left with ⟨on1,z⟩|⟨off1,x⟩ <;>
    rcases canonical a j n right with ⟨on2,w⟩|⟨off2,y⟩
  · exact z.trans w.symm
  · exact (off2 on1).elim
  · exact (off1 on2).elim
  · exact Except.ok.inj (x.symm.trans y)

def joint (P : Type) [DecidableEq P] : Model (File P) Unit Bool Unit Nat (Option Nat) where
  admissible _ := True
  possible b result := match result with
    | none => ¬∃ order n, read b order n
    | some n => expected b n ∧ ∃ order, read b order n
  derives b order _ n := read b order n
  satisfies result _ n := result = some n
  gap b _ := ∃ order, ¬∃ n, read b order n

theorem realizable : JointlyRealizable (joint P) := by
  intro b _
  by_cases done : ∃ order n, read b order n
  · obtain ⟨i,m,h⟩ := done
    exact ⟨some m,⟨canonical b i m h,i,h⟩,fun j _ n k => congrArg some (unique b i j m n h k)⟩
  · exact ⟨none,done,fun j _ n k => False.elim (done ⟨j,n,k⟩)⟩

end Obligations.Audit.BookEnding
