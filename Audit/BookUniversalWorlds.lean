import Audit.BookUniversalRun
namespace Obligations.Audit.BookFill.Universal
open Consistency Composition BookReadings BookChronology Identity Events Origin Documents
open Paragraphs BookSuretyPayment Sales.Timed
variable {P I : Type} [DecidableEq P] {r : Profile}
variable {a : Archive P} (ds : I → File a r)

def collection (i : I) := book (ds i)
def sources (i : I) := (ds i).src
local notation "C" => collection ds
local notation "S" => sources ds
local notation "T" => ties S
local notation "L" => links C
local notation "H" => historiesFrom C

variable (edge : Portfolio.Links I) (scope : (I → Lawsuits String P) → Prop)
local notation "A" => fun i => planOf ((C) i)
local notation "B" => copies C scope
local notation "M" => simultaneous105 C edge scope T

noncomputable def restrict (x : Point scope) :=
  answerFor (ds x.2) (localHistory scope x)

def agreesCourt := ∀ i j, linkedTopic C T i j .penalty →
  (ds i).src.penalty = (ds j).src.penalty

def uniform := ∀ h, scope h → ∀ x z, edge x z → Portfolio.lower A h x = Portfolio.lower A h z

theorem single_answer (court : agreesCourt ds) (money : uniform ds edge scope)
    (u : Assessment (Point scope → Lawsuits String P) Profile) (ok : (M).admissible u) :
    Witness M u (restrict ds scope) := by
  let z := restrict ds scope
  have hist : u.history = localHistory scope := ok.2
  have run (i : Point scope) : runAt ((B) i) (u.history i) (z i) := by
    rw [hist]
    exact (answer_ok (ds i.2) _).1
  have balance (i : Point scope) (k) :
      (planOf ((B) i)).ledger (z i) k = some (Portfolio.lower A i.1.val (i.2,k)) :=
    (answer_ok (ds i.2) _).2.1 _
  have joint : Witness (Portfolio.combined (fun i => planOf ((B) i)) (within edge scope)
      (fun h => h = localHistory scope)) u z := by
    apply (Portfolio.witness_iff ..).mpr
    refine ⟨?_,fun i => (run i).1⟩
    rintro ⟨⟨w,i⟩,k⟩ ⟨⟨v,j⟩,l⟩ ⟨eq,link⟩
    change w = v at eq
    subst v
    exact (balance (w,i) k).trans ((congrArg some (money w.val w.property (i,k) (j,l) link)).trans
      (balance (w,j) l).symm)
  refine ⟨⟨⟨joint.1,fun i => (run i).2⟩,?_⟩,joint.2⟩
  intro i j q rel same
  rw [hist] at same
  apply response (ds i.2) _ (ds j.2) _ q _ same
  · rintro rfl
    have off := distinct_suit .penalty
    apply court i.2 j.2
    refine ⟨rel .penalty rfl,?_⟩
    exact (query_stable _ _ _ off).symm.trans (same.trans (query_stable _ _ _ off))
  intro k hit
  have h := rel k hit
  cases k <;> exact h

end Obligations.Audit.BookFill.Universal
