import Audit.BookSyncRow
namespace Obligations.Audit.BookSync
open BookFill BookFill.Intake BookReadings AssignedSetoff
open Surety (Moment)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
variable {P B T : Type} [DecidableEq P] [DecidableEq B] [DecidableEq T]
open Consistency Composition BookSetoffIntake
open BookPositive BookSemantic BookUnified BookLedger Versions Versions.Catalog
variable {I K : Type}

theorem commute {x y : Row} (h : compatibleRows x y) : compatibleRows y x :=
  ⟨fun eq _ _ u v => (h.1 eq.symm _ _ v u).symm,
   fun eq _ _ u v => (h.2 eq.symm _ _ v u).symm⟩

theorem merge (base : Row) (rows : I → Row) (good : ∀ i j, compatibleRows (rows i) (rows j)) :
    (∃ k, exactRegister (extend base rows) k) ↔ ∀ i, compatibleRows base (rows i) := by
  constructor
  · rintro ⟨k,h⟩ i
    exact Desk.together (records h none) (records h (some i))
  intro h
  let f := extend base rows
  have pairs (i j) : compatibleRows (f i) (f j) := by
    cases i <;> cases j
    · exact ⟨fun _ _ _ u v => Option.some.inj (u.symm.trans v),
        fun _ _ _ u v => Option.some.inj (u.symm.trans v)⟩
    · exact h _
    · exact commute (h _)
    · exact good _ _
  obtain ⟨c,hc⟩ := Desk.registry (fun i => (f i).hearing) (fun i => (f i).award)
    (fun i j => (pairs i j).1)
  obtain ⟨b,hb⟩ := Desk.registry (fun i => (f i).loss) (fun i => (f i).amount)
    (fun i j => (pairs i j).2)
  exact ⟨⟨c,b⟩,hc,hb⟩

def joined (base : Row) (f : I → Option Row) (k : Desk.Register) :=
  ∃ rows, (∀ i, f i = some (rows i)) ∧ exactRegister (extend base rows) k

theorem joined_unique (base : Row) (f : I → Option Row) (k l : Desk.Register)
    (hk : joined base f k) (hl : joined base f l) : k = l := by
  obtain ⟨x,p,h⟩ := hk
  obtain ⟨y,q,g⟩ := hl
  have eq : x = y := funext fun i => Option.some.inj ((p i).symm.trans (q i))
  subst y
  exact unique_register _ _ _ h g

theorem join_exact (base : Row) (f : I → Option Row) (ok : Desk.consistent f) :
    (∃ k, joined base f k) ↔ ∀ i, Desk.agrees (some base) (f i) = true := by
  obtain ⟨rows,done,pairs⟩ := ok
  simp only [done,Desk.agrees_exact]
  rw [← merge base rows pairs]
  constructor
  · rintro ⟨k,x,h,g⟩
    have eq : rows = x := funext fun i => Option.some.inj ((done i).symm.trans (h i))
    subst x
    exact ⟨k,g⟩
  rintro ⟨k,h⟩
  exact ⟨k,rows,done,h⟩

end Obligations.Audit.BookSync
