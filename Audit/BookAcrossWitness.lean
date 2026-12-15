import Audit.BookAcrossPayments
namespace Obligations.Audit.BookAcrossWitness
open BookAcrossPayments BookAfterCut
open BookSameData (Facts Expenses Choice)
open SuretyConsistency (FilingBounds)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
variable {z : Facts} (e : Expenses) (rows : List BookShareHistory.Row)
  (points : List BookBeneficiary.Point) (r : Policy)

def noneRequired : Query := fun _ _ => False

theorem freely (start : BookSameData.View z) (bg : background e rows points)
    (f : Choice) (ok : total f) (order : follows r f) :
    ∃ o, outcome z e rows points r noneRequired o ∧ ∀ x, usable x → o.choose x = f x := by
  let q : Query := fun x n => usable x ∧ n = f x
  have co : coherent r q := by
    constructor
    · rintro x _ ⟨h,rfl⟩
      exact ok x h
    rintro x _ y _ ⟨h,rfl⟩ ⟨k,rfl⟩
    exact order x y h k
  obtain ⟨_,o,a,b,hit,c⟩ := (joint105 _ _ _ _ _ start q (fun _ _ h => h.1)).mpr ⟨bg,co⟩
  exact ⟨o,⟨a,b,fun _ _ no => False.elim no,c⟩,fun x h => hit x _ ⟨h,rfl⟩⟩

theorem endpoints105 (start : BookSameData.View z) (bg : background e rows points) :
    ∃ l h, outcome z e rows points r noneRequired l ∧ outcome z e rows points r noneRequired h ∧
      ∀ x, usable x → l.choose x = lo x ∧ h.choose x = hi x := by
  obtain ⟨l,a,u⟩ := freely _ _ _ r start bg lo (fun _ h => ⟨Nat.le_refl _,h⟩)
    (fun x y _ _ b => (ends r x y b).1)
  obtain ⟨h,b,v⟩ := freely _ _ _ r start bg hi (fun _ k => ⟨k,Nat.le_refl _⟩)
    (fun x y _ _ c => (ends r x y c).2)
  exact ⟨l,h,a,b,fun x k => ⟨u x k,v x k⟩⟩

open BookSameData (minorFile bill firstDay)
open BookNetReceipts (opening)
open BookEditionsTests (doc)
def demand := [doc 3 1000 []]
def versions := [sVersion demand,pVersion demand]
def empty : Prior minorFile opening := fun _ _ => False


def observed (v : Example) := BookAfterCutOrder.reading v.t (BookEditions.extreme v.t.day false v.docs)
theorem seen (v : Example) : observed v ∈ keys v :=
  List.mem_map.mpr ⟨_,BookEditions.member _ _ _,rfl⟩
theorem sLower : lo (observed (sVersion demand)) = 450 := rfl
theorem pUpper : hi (observed (pVersion demand)) = 300 := rfl
theorem pLower : lo (observed (pVersion demand)) = 300 := rfl

theorem separation105 :
    (¬ ∃ n, accepted bill [] BookEditionsTests.points r empty (pending versions) n) ∧
    ∃ o, outcome minorFile bill [] BookEditionsTests.points r noneRequired o ∧
      o.choose (observed (sVersion demand)) = 450 ∧
      o.choose (observed (pVersion demand)) = 300 := by
  constructor
  · rintro ⟨n,h⟩
    have u := ((interval105 _ _ _ _ firstDay empty _ n).mp h).2.2.2.1
    have l := (u _ ⟨sVersion demand,List.Mem.head _,seen _⟩).1
    have b := (u _ ⟨pVersion demand,.tail _ (.head _),seen _⟩).2
    rw [sLower] at l
    rw [pUpper] at b
    omega
  obtain ⟨o,_,a,_,f⟩ := endpoints105 bill [] BookEditionsTests.points r firstDay BookAcrossPayments.bg
  have eq (v : Example) := (f _ (validKey v _ (seen v))).1
  exact ⟨o,a,(eq _).trans sLower,(eq _).trans pLower⟩

end Obligations.Audit.BookAcrossWitness
