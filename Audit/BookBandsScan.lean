import Audit.BookBandsAddition
import Audit.BookChronologyHistory
namespace Obligations.Audit.BookBands
open Surety.Deadline

open Surety BookChronology Security Consistency Composition
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]
  (out : PostedPayments Id Party) (m : Moment) (day : Nat)
  (xs ys : Lawsuits Id Party)
local notation "Z" => MProd.mk 0 (MProd.mk 0 0)
local notation "summary" => summaryOf out m day

def merge (a b : State) : State :=
  ⟨a.1+b.1,max a.2.1 b.2.1,a.2.2+b.2.2⟩

theorem merge_assoc (a b c : State) : merge (merge a b) c = merge a (merge b c) := by
  simp [merge,Nat.add_assoc,Nat.max_assoc]

theorem merge_zero (a : State) : merge a Z = a := by
  rcases a with ⟨_,_,_⟩
  simp [merge]

theorem scan_shift (r : State) :
    scan out.file m day xs r = .ok (merge r (summary xs)) := by
  induction xs generalizing r with
  | nil => rw [show summary [] = Z from rfl,merge_zero]; rfl
  | cons x xs ih =>
    have stepAt : ∃ a : State, ∀ b : State, BookChronology.step out.file m day x b = .ok (.yield (merge b a)) := by
      let loan := postedInstallments out.file.loan out.file.journal
      let d := x.atTime.day
      let prior := loanPosition loan out.file.status out.file.calendar (d - 1)
      let n := if d = 0 then 0 else min x.principalClaimed prior.due
      let l := n - (totalBy loan.payments day - totalBy loan.payments (d-1))
      unfold BookChronology.step
      dsimp only
      split
      · exact ⟨Z,fun b => by rw [merge_zero]⟩
      split
      · exact ⟨⟨n,0,0⟩,fun b => by simp [merge,n,d,prior,loan]⟩
      exact ⟨⟨0,l,n⟩,fun b => by simp [merge,l,n,d,prior,loan]⟩
    obtain ⟨a,stepEq⟩ := stepAt
    have move (b : State) : scan out.file m day (x::xs) b = .ok (merge b (merge a (summary xs))) := by
      rw [← merge_assoc,← ih]
      unfold scan
      rw [List.forIn_cons,stepEq]
      rfl
    have h := (summary_ok out m day (x::xs)).1
    rw [move] at h
    have eq := Except.ok.inj h
    rw [← eq,show merge Z (merge a (summary xs)) = merge a (summary xs) by simp [merge]]
    exact move r

theorem summary_join : summary (xs ++ ys) = merge (summary xs) (summary ys) := by
  have split (zs : Lawsuits Id Party) (r : State) :
      scan out.file m day (zs ++ ys) r =
        scan out.file m day ys (merge r (summary zs)) := by
    induction zs generalizing r with
    | nil => rw [show summary [] = Z from rfl,merge_zero]; rfl
    | cons x zs ih =>
      have stepAt : ∃ a, BookChronology.step out.file m day x r = .ok (.yield a) := by
        unfold BookChronology.step
        dsimp only
        split <;> first | exact ⟨_,rfl⟩ | split <;> exact ⟨_,rfl⟩
      obtain ⟨a,hit⟩ := stepAt
      have move (bs) : scan out.file m day (x::bs) r = scan out.file m day bs a := by
        unfold scan
        rw [List.forIn_cons,hit]
        rfl
      have eq := scan_shift out m day (x::zs) r
      rw [move,scan_shift out m day zs] at eq
      rw [List.cons_append,move,ih,Except.ok.inj eq]
  have e := (summary_ok out m day (xs++ys)).1
  rw [split,scan_shift out m day ys] at e
  have eq := (Except.ok.inj e).symm
  simpa [merge] using eq

end Obligations.Audit.BookBands
