import Audit.BookPactRegisterPost
namespace Obligations.Audit.BookPactRegister
open BookNamedBond (Scenario consistent)
open BookPrioritySheet BookChoiceGroups BookRemedies BookFill
open PersonalLiquidationConsistency (Sequence)
open PartialPerformanceConsistency
open BookFill.ChargeTests BookSuretyPayment ParagraphSources Paragraphs
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
set_option quotPrecheck false
variable (part objected intact yes : Bool) (seq : Sequence) (delta : Int)
variable (f : File) (g : Option Pick) (a : Account) (m : Menu)
variable (mail : BookChoiceGroups.Mail) (gs : Grants)
variable (x : Case) (xs : List Case) (detail : Bool)

open Intercreditor BookRanks
variable (payments : Stream)

theorem singleton (v : Version) (who : String) (n : Nat) :
    allowed v [(who,n)] = true ↔ n ≤ limits v who := by
  simp [allowed,List.all_eq_true,paid,sumBy]

theorem distinguish (v w : Version) (ok : feasible v = true) (ok' : feasible w = true) :
    (∀ ys, issued ys v ↔ issued ys w) ↔ limits v = limits w := by
  constructor
  · intro all
    funext who
    have e (n : Nat) := all [(who,n)]
    simp only [issuedExact _ _ ok,issuedExact _ _ ok',singleton] at e
    exact Nat.le_antisymm ((e _).mp (Nat.le_refl _)) ((e _).mpr (Nat.le_refl _))
  intro eq ys
  rw [issuedExact _ _ ok,issuedExact _ _ ok',allowedExact,allowedExact,eq]

theorem future105 (h : shared part objected intact yes seq delta f g a m mail gs x xs detail) :
    (∀ w ∈ x :: xs, ∀ ys, issued ys x.2 ↔ issued ys w.2) ↔
      ∀ w ∈ x :: xs, limits x.2 = limits w.2 := by
  have law := ((together105 ..).mp h).2
  exact ⟨fun all w u => (distinguish _ _ (law x (by simp)).1 (law w u).1).mp (all w u),
    fun eq w u => (distinguish _ _ (law x (by simp)).1 (law w u).1).mpr (eq w u)⟩

theorem test105 (h : shared part objected intact yes seq delta f g a m mail gs x xs detail)
    (w : Case) (mem : w ∈ x :: xs) (who : String) (less : limits x.2 who < limits w.2 who) :
    let probe := [(who,limits x.2 who + 1)]
    ¬ issued probe x.2 ∧ issued probe w.2 ∧
      ¬ continued part objected intact yes seq delta f g a m mail gs x xs detail probe := by
  intro probe
  have law := ((together105 ..).mp h).2
  have no : ¬ issued probe x.2 := by
    rw [issuedExact _ _ (law x (by simp)).1,singleton]
    omega
  exact ⟨no,(issuedExact _ _ (law w mem).1).mpr ((singleton ..).mpr less),
    fun all => no (all.2 x (by simp))⟩

def notify (k : Bool) (c : Case) : Case := (c.1,{c.2 with informed := k})

theorem notice105 (k : Bool) :
    shared part objected intact yes seq delta f g a m mail gs (notify k x) (xs.map (notify k)) detail ↔
    shared part objected intact yes seq delta f g a m mail gs x xs detail := by
  rw [together105,together105,List.map_map]
  change (_ ∧ ∀ w ∈ (x :: xs).map (notify k), _) ↔ _
  apply and_congr_right
  intro _
  constructor
  · intro all w h
    exact all (notify k w) (List.mem_map.mpr ⟨w,h,rfl⟩)
  intro all t mem
  obtain ⟨w,u,rfl⟩ := List.mem_map.mp mem
  exact all w u

end Obligations.Audit.BookPactRegister
