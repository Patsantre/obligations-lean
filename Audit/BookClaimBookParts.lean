import Audit.BookClaimBook
namespace Obligations.Audit.BookClaimBookParts
open BookClaimSetoff (Timing basisDay)
open BookClaimSetoffCase (data link u balances)
open BookClaimMixedTests (r)
open BookClaimRationalOrder (Trial)
open BookClaimCessionTests (buyer)
open BookOverdue (day)
open BookPointLinks (Receipt)
open BookClaimOpening (Key source)
open AssignedSetoff (Reading)
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

open BookClaimBook
open BookClaimScale (magnify)
open BookClaimSeriesTests (equal)
open BookClaimChannels (legal)
open BookClaimDivision (Line)

def late (k z : Nat) : Line := ⟨⟨231*k+z,90*k⟩,30*k-z⟩

theorem exactLine (t : Trial data) : t.ys = [late t.k t.z] := by
  have need := ((data.run_iff ..).mp t.success).2
  have aux : ∀ ys, legal (data.start t.k t.z) [magnify t.k u] ys →
      ys = [late t.k t.z] := by
    intro ys g
    match ys with
    | [] => contradiction
    | _::_::_ => exact False.elim g.2
    | [⟨⟨p,q⟩,w⟩] =>
      obtain ⟨o,k,⟨a,c,m,_⟩,e⟩ := g.1
      change BookImpute.choose equal = .ok o at k
      have h : o = .proportional := Except.ok.inj (k.symm.trans rfl)
      subst o
      let held := t.k*290-t.k*30+t.z-t.k*29
      change p ≤ held at a
      change q ≤ t.k*100-t.k*10 at c
      change p+q = min (t.k*351) (held+(t.k*100-t.k*10)) at m
      change p+q+w = t.k*351 at e
      have := (balances t).2.2.2
      dsimp [held] at *
      simp only [late,List.cons.injEq,Line.mk.injEq,PaymentAllocation.Amounts.mk.injEq]
      refine ⟨⟨⟨?_,?_⟩,?_⟩,trivial⟩ <;> omega
  exact aux _ need

def partition (k z used : Nat) :=
  z+used ≤ 30*k ∧ 30*k ≤ 59*k-z ∧ 59*k-z ≤ 290*k ∧
  z+(59*k-z-30*k)+10*k = k*r.money.amount ∧
  290*k-(59*k-z)+(100*k-10*k)+(late k z).spare = k*u.money.amount ∧
  290*k-(59*k-z) = (late k z).share.first ∧
  100*k-10*k = (late k z).share.second ∧
  z+used+(30*k-z-used)+(59*k-z-30*k)+(290*k-(59*k-z)) = 290*k

theorem safe (t : Trial data) (used : Nat) (le : used ≤ t.k) :
    partition t.k t.z used ∧ t.last.acquired-used = 30*t.k-t.z-used := by
  obtain ⟨_,_,eq,h⟩ := balances t
  have a : r.money.amount = 39 := rfl
  have b : u.money.amount = 351 := rfl
  simp only [partition,a,b,late,eq]
  repeat' constructor <;> omega

def edge : Trial data :=
  ⟨1,29,[late 1 29],by decide,(data.run_iff ..).mpr
    ⟨⟨by decide,by decide⟩,(BookClaimChannels.correct ..).mp rfl⟩⟩

end Obligations.Audit.BookClaimBookParts
