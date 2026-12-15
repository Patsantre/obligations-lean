import Audit.BookVersionsAnswer
namespace Obligations.Audit.BookFill.Versions
open Consistency Composition BookReadings BookChronology Identity Documents
open ParagraphFields BookPropagation
variable {P I : Type} [DecidableEq P] {r : Profile}

open Origin Events Sales.Timed Paragraphs BookSuretyPayment
variable (s : Source P r)
variable (reg : Register P) (src : I → Source P r)
  (changes : ∀ i, Revision (books src i)) (hs : ∀ i, reflects (src i) reg)
local notation "DS" => Sales.Timed.revised (books src) changes
local notation "B" => expanded DS
local notation "M" => family DS (ties src)
local notation "A" => fun i => planOf (expanded DS i)

noncomputable def results (readings : ∀ i, reflects (src i) reg) (v : Version I P) :=
  answer (src v.1) reg (changes v.1) (readings v.1) v.2

theorem witness (readings : ∀ i, reflects (src i) reg)
    (u : Assessment (Version I P → Lawsuits String P) Profile) (ok : (M).admissible u) :
    Witness M u (results reg src changes readings) := by
  let z := results reg src changes readings
  have hist : u.history = Prod.snd := ok.2
  have run (i) : runAt ((B) i) (u.history i) (z i) := by
    rw [hist]
    exact (correct _ reg (changes i.1) (readings i.1) i.2).1
  have low (i : Version I P) (k) :
      (planOf ((B) i)).ledger (z i) k = some ((planOf ((B) i)).low (u.history i) k) := by
    rw [hist]
    exact (correct _ reg (changes i.1) (readings i.1) i.2).2.1 _
  have joint : Witness (Portfolio.combined A (commonFields DS) (fun h => h = Prod.snd)) u z := by
    apply (Portfolio.witness_iff ..).mpr
    refine ⟨?_,fun i => (run i).1⟩
    rintro ⟨⟨i,xs⟩,k⟩ ⟨⟨j,ys⟩,l⟩ ⟨e,h⟩
    change k = l at e
    subst l
    unfold Portfolio.field
    dsimp only
    rw [low,low,hist]
    apply congrArg some
    change (planOf ((DS) i)).low xs k = (planOf ((DS) j)).low ys k
    cases k <;> first
      | exact payment_fields _ _ _ _ h _ (by intro bad; cases bad) (by intro bad; cases bad)
      | exact same_lower _ _ _ _ h
      | (change i = j at h; subst j; rfl)
  refine ⟨⟨⟨joint.1,fun i => (run i).2⟩,?_⟩,joint.2⟩
  intro i j q rel eq
  change reply ((B) i) (z i) q = reply ((B) j) (z j) q
  rcases split_rows q with fix | rfl | ⟨k,rfl⟩
  · rw [(run i).2 _ fix,(run j).2 _ fix,eq]
  · rw [suit_reply _ _ _ (run i).1,suit_reply _ _ _ (run j).1,low,low,same_lower _ _ _ _ eq]
  apply (triple_eq ..).mpr
  have off := distinct_suit k
  rw [query_stable _ _ _ off,query_stable ((B) j) _ _ off] at eq
  have link : linkedTopic (books src) (ties src) i.1 j.1 k :=
    ⟨rel k rfl,(same_query _ (changes i.1) _ off).trans
      (eq.trans (same_query _ (changes j.1) _ off).symm)⟩
  exact (correct _ reg (changes i.1) (readings i.1) i.2).2.2 k |>.trans
    ((congrArg some (aligned reg src readings _ _ _ link)).trans
      ((correct _ reg (changes j.1) (readings j.1) j.2).2.2 k).symm)

end Obligations.Audit.BookFill.Versions
