import Audit.BookOrderAutomatic
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I J : Type} [DecidableEq P]
set_option maxRecDepth 8192
set_option maxHeartbeats 850000

structure Constraint where
  reads : List Edge
  run : Relation → Bool
  stable : ∀ f g : Relation, (∀ x ∈ reads, f x = g x) → run f = run g

def prior (x y : Event) : Constraint :=
  ⟨[(x,y)],fun r => r (x,y),fun _ _ h => h _ (.head _)⟩

variable (cs : I → Constraint) (ids : List I)
def support := distinct (ids.bind fun i => (cs i).reads)
def solve :=
  let ks := support cs ids
  (choices ks).any fun f => (ids.all fun i => (cs i).run f) && possible ks f

theorem includedRead (i : I) (m : i ∈ ids) (x : Edge) (h : x ∈ (cs i).reads) :
    x ∈ support cs ids :=
  (member ..).mpr ((Composition.member_bind ..).mpr ⟨i,m,h⟩)

theorem solve_exact :
    solve cs ids = true ↔ ∃ r, chronological r ∧ ∀ i ∈ ids, (cs i).run r = true := by
  simp only [solve,List.any_eq_true,Bool.and_eq_true,List.all_eq_true]
  constructor
  · rintro ⟨f,_,yes,possibleF⟩
    obtain ⟨r,h,e⟩ := (possible_exact ..).mp possibleF
    exact ⟨r,h,fun i m => ((cs i).stable r f (fun x k => e x (includedRead cs ids i m x k))).trans (yes i m)⟩
  rintro ⟨r,h,yes⟩
  obtain ⟨f,m,e⟩ := covers (support cs ids) r
  exact ⟨f,m,fun i k => ((cs i).stable f r (fun x a => e x (includedRead cs ids i k x a))).trans
    (yes i k),(possible_exact ..).mpr ⟨r,h,fun x a => (e x a).symm⟩⟩

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
