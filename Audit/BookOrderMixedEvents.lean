import Audit.BookOrderMixedGlobal
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I J : Type} [DecidableEq P]
set_option maxRecDepth 8192
set_option maxHeartbeats 850000

def original (x : Event) : Event := (x.1,2*x.2)
def extra (t : Moment) (kind ref : Nat) : Event := (t,2*pack kind ref+1)
def liftEdge (e : Edge) : Edge := (original e.1,original e.2)
def restrict (r : Relation) : Relation := r ∘ liftEdge

theorem separateKinds (x : Event) (t : Moment) (k n : Nat) : original x ≠ extra t k n := by
  intro eq
  have bad : 2*x.2 = 2*pack k n+1 := congrArg Prod.snd eq
  omega

theorem extra_inj (t u : Moment) (k l n m : Nat) :
    extra t k n = extra u l m ↔ t = u ∧ k = l ∧ n = m := by
  simp only [extra,Prod.mk.injEq,Nat.add_right_cancel_iff]
  rw [← pack_inj]
  apply and_congr_right
  intro _
  omega

theorem original_inj (x y : Event) : original x = original y ↔ x = y := by
  obtain ⟨t,n⟩ := x
  obtain ⟨u,m⟩ := y
  simp only [original,Prod.mk.injEq]
  apply and_congr_right
  intro _
  omega

theorem suborder {r : Relation} (ok : chronological r) : chronological (restrict r) := by
  refine ⟨⟨fun x => ok.1.irrefl (original x),?_,fun a b c =>
    ok.1.trans (original a) (original b) (original c)⟩,fun e => ok.2 (liftEdge e)⟩
  intro x y ne
  exact ok.1.total _ _ (fun h => ne ((original_inj x y).mp h))

def posting (o : Observation Edge) : Constraint where
  reads := (keys o).map liftEdge
  run := fun r => decide (amount o (restrict r) = o.gross)
  stable := by
    intro f g h
    have eq := local_amount o (restrict f) (restrict g) (fun k m => h _ (List.mem_map_of_mem _ m))
    simp only [eq]

theorem posting_exact (o : Observation Edge) (r : Relation) :
    (posting o).run r = true ↔ accepts o (restrict r) := by
  simp [posting,accepts]

def combine (obs : I → Observation Edge) (extraRules : J → Constraint) : I ⊕ J → Constraint
  | .inl i => posting (obs i)
  | .inr j => extraRules j

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
