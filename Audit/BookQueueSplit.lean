import Audit.BookQueueCounter
namespace Obligations.Audit.BookQueue
open PaymentComponents CourtInterestSettlement

def stage (d : Opening) (o : Priority) (paid : Nat) (r : Report) (h : posts d o paid r) :
    Opening := ⟨r.ordinary,(accounting d o paid r h).1,r.sanctions⟩

def sequence (d : Opening) (o : Priority) (a b : Nat) (r : Report) :=
  ∃ (m : Report) (h : posts d o a m) (t : Report),
    posts (stage d o a m h) o b t ∧
    r = {t with excess := m.excess + t.excess}

theorem split_exact (d : Opening) (o : Priority) (a b : Nat) (r : Report) :
    posts d o (a+b) r ↔ sequence d o a b r := by
  let step := d.ordinary.settle a o
  have bal : step.remaining.total + a = d.ordinary.total + step.unapplied :=
    settlementConserves ..
  have p : step.unapplied = a - d.ordinary.total := (lastInLine ..).2
  have q : (d.ordinary.settle (a+b) o).unapplied =
      step.unapplied + (step.remaining.settle b o).unapplied := by
    rw [(lastInLine ..).2,(lastInLine step.remaining ..).2]
    omega
  have e (m : Report) (h : posts d o a m) :
      m.excess + (b - (stage d o a m h).total) = a+b-d.total := by
    have sum := (accounting d o a m h).2.1
    have rem := h.2.2
    simp only [Opening.total,stage] at sum rem ⊢
    omega
  constructor
  · rintro ⟨ordinary,rest,over⟩
    rw [q,split] at rest
    obtain ⟨u,v,w⟩ := rest
    let m : Report := ⟨step.remaining,u,a-d.total⟩
    have h : posts d o a m := ⟨rfl,v,rfl⟩
    refine ⟨m,h,{r with excess := b - (stage d o a m h).total},⟨?_,w,rfl⟩,?_⟩
    · exact ordinary.trans (WireBook.split ..).symm
    rw [e m h,← over]
  rintro ⟨m,h,t,ht,rfl⟩
  refine ⟨?_,?_,?_⟩
  · have g := ht.1
    simp only [stage,h.1] at g
    exact g.trans (WireBook.split ..)
  · rw [q,split]
    have g := ht.2.1
    simp only [stage,h.1] at g
    exact ⟨m.sanctions,h.2.1,g⟩
  exact (congrArg (m.excess + ·) ht.2.2).trans (e m h)

def journal (o : Priority) (d : Opening) : List Nat → Report → Prop
  | [], r => r = ⟨d.ordinary,d.sanctions,0⟩
  | a::xs, r => ∃ (m : Report) (h : posts d o a m) (t : Report),
      journal o (stage d o a m h) xs t ∧ r = {t with excess := m.excess+t.excess}

theorem journal_iff (d : Opening) (o : Priority) (xs : List Nat) (r : Report) :
    journal o d xs r ↔ posts d o (xs.foldr (· + ·) 0) r := by
  induction xs generalizing d r with
  | nil =>
    have zero : d.ordinary.settle 0 o = ⟨d.ordinary,0⟩ := by
      obtain ⟨i,j,k,x,u,v⟩ := o
      cases i <;> cases j <;> cases k <;> try contradiction
      all_goals simp [Debt.settle,Settlement.payPart,Debt.setAmount,Debt.amount]
    have w : posts d o 0 ⟨d.ordinary,d.sanctions,0⟩ := by
      simp [posts,zero,residual]
    exact ⟨fun h => (show r = _ from h).symm ▸ w,
      fun h => (determinate d o 0).mpr (.inl (Nat.zero_sub _)) _ _ h w⟩
  | cons a xs ih =>
    simp only [journal,List.foldr,split_exact d o a,sequence,ih]

open Consistency Composition BookFill BookFill.ChargeTests
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
def accountLaw (y : Block.values (tillBlock counter)) :=
  ∃ s, award y = some (.ok s) ∧ ∀ xs : List Nat,
    (∃ r, journal statutory (next y s) xs r) ∧
    ((∀ x z, journal statutory (next y s) xs x → journal statutory (next y s) xs z → x = z) ↔
      xs.foldr (· + ·) 0 ≤ 2000 ∨ 2030 ≤ xs.foldr (· + ·) 0)

theorem account_exact (y : Block.values (tillBlock counter))
    (h : Block.solved ⟨none,.prohibited⟩ BookReadings.sarbash (tillBlock counter) (tillSource counter) y) :
    accountLaw y := by
  refine ⟨_,limit y h,fun xs => ?_⟩
  simp only [journal_iff]
  refine ⟨realizable ..,?_⟩
  rw [determinate]
  obtain ⟨_,_,p,_⟩ := counter_test y h
  simp only [settledBySource,next,AmountsDue.total,Debt.total,p,or_false]
  omega

end Obligations.Audit.BookQueue
