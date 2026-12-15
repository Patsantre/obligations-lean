import Audit.BookJointFieldsHistory
namespace Obligations.Audit.BookJointFields
open BookFill BookFill.Identity
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
variable {Id Party I : Type} [DecidableEq Id] [DecidableEq Party] {r : Profile}
variable (d : Case Id Party r)
local notation "D" => rest d.terms d.rows
local notation "R" => refsAt (location d.p d.cut d.day D)
local notation "W" => whole d.p d.out d.a d.b d.other d.cut d.day d.amount D
local notation "F" => BookColumns.book R W
local notation "AssessD" => fun xs => assess (stamp d.cut d.day xs) r
set_option maxHeartbeats 1500000
local notation "U" => index R (paragraph Tag.suit,())
local notation "M" => registry R (BookColumns.plan R W) (domain (histories d.cut d.day) r)
local notation "L" => fun xs => lo d.amount (summaryOf d.out d.cut d.day xs)

open BookCoherence
local notation "PlanD" => BookColumns.plan R W
local notation "ScopeD" => histories d.cut d.day

variable {T : Type} (mark : Assessment (Lawsuits Id Party) Unit → (BookSuretyPayment.Key ⊕ d.X) → T)
local notation "Upper" => fun xs => hi d.amount (summaryOf d.out d.cut d.day xs)
local notation "B" => stamp d.cut d.day

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
local notation "Sol" => BookGround.fits R PlanD mark r ScopeD
local notation "KeyD" => BookSuretyPayment.Key ⊕ d.X
local notation "Req" => Subtype (@histories Id Party d.cut d.day) × (Paragraph × Unit)
local notation "FullW" => World R PlanD T

theorem reroute (w : FullW) (ok : Sol w) (xs ys : Lawsuits Id Party)
    (q : Paragraph) (k : KeyD) (tagged : mark (B xs) k = mark (B ys) k)
    (x : Answer R F (index R (q,())))
    (e : BookGround.pick R PlanD mark r w (B xs) (index R (q,())) = some x)
    (hit : ((PlanD).write (q,()) x k).isSome) :
    ∃ y, BookGround.pick R PlanD mark r w (B ys) (index R (q,())) = some y ∧
      (PlanD).write (q,()) y k = some (w ⟨.inl k, mark (B xs) k⟩) := by
  obtain ⟨y,ey,_,g⟩ := ok (B ys) rfl (q,()) (active105 d (B ys) rfl (q,()))
  change BookGround.pick R PlanD mark r w (B ys) (index R (q,())) = some y at ey
  have yes : ((PlanD).write (q,()) y k).isSome := by
    by_cases h : q = paragraph .suit
    · subst q
      exact status105 d k x y hit
    have same : x = y := Option.some.inj
      (e.symm.trans ((stable105 d mark w xs ys q h).trans ey))
    exact same ▸ hit
  refine ⟨y,ey,?_⟩
  cases v : (PlanD).write (q,()) y k with
  | none => rw [v] at yes; contradiction
  | some u =>
    rw [tagged]
    exact congrArg some (g k u v).symm

def sample (xs : Lawsuits Id Party) : List (Req) :=
  ParagraphReview.paragraphs.map fun q => (⟨B xs,rfl⟩,(q,()))

theorem oneHistory (k : KeyD) (xs : Lawsuits Id Party) :
    readers R PlanD mark r ScopeD k (mark (B xs) k) (sample d xs) := by
  intro w ok v h
  obtain ⟨b,hb,tagged,⟨q,_⟩,_,x,e,hit⟩ :=
    (BookGround.publish_exact _ _ _ _ _ _ ok _ _ _).mp h
  have eq : b = B b.history := hb
  rw [eq] at tagged e
  have present : ((PlanD).write (q,()) x k).isSome := by rw [hit]; rfl
  obtain ⟨y,g,f⟩ := reroute d mark w ok b.history xs q k tagged x e present
  have value := BookGround.reports_value _ _ _ _ _ _ ok _ _ _
    ((BookGround.publish_exact _ _ _ _ _ _ ok _ _ _).mp h)
  rw [tagged,value] at f
  let i : Req := (⟨B xs,rfl⟩,(q,()))
  refine ⟨i,List.mem_map.mpr ⟨q,ParagraphReview.covers q,rfl⟩,?_⟩
  simp [wrote,view,i,g,line,liftLine,label,IdentityCompact.recordAt]
  exact f

theorem readers105 (k : KeyD) (t : T) :
    ∃ xs, readers R PlanD mark r ScopeD k t (sample d xs) := by
  by_cases yes : ∃ xs, mark (B xs) k = t
  · obtain ⟨xs,rfl⟩ := yes
    exact ⟨xs,oneHistory d mark k xs⟩
  refine ⟨[],fun w ok v h => ?_⟩
  obtain ⟨b,hb,eq,_⟩ := (BookGround.publish_exact _ _ _ _ _ _ ok _ _ _).mp h
  have g : b = B b.history := hb
  rw [g] at eq
  exact False.elim (yes ⟨_,eq⟩)

end Obligations.Audit.BookJointFields
