import Audit.BookFilingUnits
namespace Obligations.Audit.BookFilingIntersection
open BookFilingIdentity BookFilingFamily BookFilingUnits BookAfterCut
open BookSameData (minorFile firstDay bill View Expenses)
open BookAcrossPayments (bg background)
open BookEditionsTests (points)
open Surety.Deadline
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

variable (r : Policy) (e : Expenses) (xs : List BookShareHistory.Row) (zs : List BookBeneficiary.Point)

def computed (f : File minorFile → BookSameData.Choice) :=
  ∀ c bs, 6 ≤ c.window.last → (∀ b ∈ bs, valid b) → c.filings = bs.map action →
    f c (short c) = answer c bs

theorem allUnits105 (start : View minorFile) (ok : background e xs zs) :
    ∃ k, common e xs zs r minorFile k ∧ ∃ g, respond r family g ∧ computed g := by
  obtain ⟨k,h,g,j⟩ := (fine105 e xs zs r family start).mpr ⟨ok,fun a h =>
    nonempty a (allRows a (ready a h).1 (ready a h).2)⟩
  exact ⟨k,h,g,j,fun c bs time v eq =>
    (union105 c bs e xs zs r start ok time v eq _).mp ⟨k,h,g,j,rfl⟩⟩

theorem invariant (f : File minorFile → BookSameData.Choice) (h : computed f)
    (a b : File minorFile) (ds ts : List Band)
    (ha : 6 ≤ a.window.last) (hb : 6 ≤ b.window.last)
    (va : ∀ x ∈ ds, valid x) (vb : ∀ x ∈ ts, valid x)
    (fa : a.filings = ds.map action) (fb : b.filings = ts.map action)
    (cap : a.t.amount = b.t.amount) (debt : unpaid a = unpaid b)
    (same : ∀ i, BookBands.inside (unpaid a) i → (BookBands.hit ds i ↔ BookBands.hit ts i)) :
    f a (short a) = f b (short b) := by
  rw [h a ds ha va fa,h b ts hb vb fb,answer,answer,cap,←debt,BookBands.coverage_eq _ same]

def record (t : Day minorFile payments9) (bs : List Band) : File minorFile :=
  ⟨payments9,BookEditionsTests.base.1,t,⟨.fixed,10⟩,bs.map action⟩

def a : Band := ⟨1400,1500⟩
def part : Band := ⟨1450,1550⟩
def b : Band := ⟨1500,1600⟩
def duplicateFile := record early [a,a]
def overlapFile := record early [a,part]
def separateFile := record early [a,b]

theorem summaries :
    short duplicateFile = short overlapFile ∧ short overlapFile = short separateFile ∧
    short duplicateFile = ⟨500,100,200,0⟩ ∧ unpaid duplicateFile = ⟨1400,2100⟩ :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem known :
    family duplicateFile ∧ family overlapFile ∧ family separateFile := by
  have x : valid a := ⟨by decide,by decide,by decide⟩
  have y : valid part := ⟨by decide,by decide,by decide⟩
  have z : valid b := ⟨by decide,by decide,by decide⟩
  exact ⟨⟨by decide,[a,a],by simp [x],rfl⟩,⟨by decide,[a,part],by simp [x,y],rfl⟩,
    ⟨by decide,[a,b],by simp [x,z],rfl⟩⟩

theorem difference :
    top duplicateFile = 100 ∧ bottom overlapFile = 150 ∧ top overlapFile = 150 ∧
    bottom separateFile = 200 ∧ top separateFile = 200 :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem collision105 :
    (¬ coarse bill [] points r family) ∧
    ∃ k, common bill [] points r minorFile k ∧ ∃ g, respond r family g ∧
      g duplicateFile (short duplicateFile) = 100 ∧ g overlapFile (short overlapFile) = 150 ∧
      g separateFile (short separateFile) = 200 := by
  constructor
  · intro h
    have compare := ((coarse105 _ _ _ _ _ firstDay).mp h).2
    have k : below r (short separateFile) (short duplicateFile) := by
      rw [summaries.1,summaries.2.1]
      exact BookAfterCut.refl _ _
    have bad : 200 ≤ 100 := compare separateFile duplicateFile known.2.2 known.1 k
    exact (by decide : ¬200 ≤ 100) bad
  obtain ⟨k,h,g,u,_⟩ := allUnits105 r bill [] points firstDay bg
  refine ⟨k,h,g,u,?_,?_,?_⟩
  · have t : 100 ≤ g duplicateFile (short duplicateFile) ∧ g duplicateFile (short duplicateFile) ≤ 100 :=
      (range _ _).mp (u.2.1 _ known.1)
    exact Nat.le_antisymm t.2 t.1
  · have t : 150 ≤ g overlapFile (short overlapFile) ∧ g overlapFile (short overlapFile) ≤ 150 :=
      (range _ _).mp (u.2.1 _ known.2.1)
    exact Nat.le_antisymm t.2 t.1
  have t : 200 ≤ g separateFile (short separateFile) ∧ g separateFile (short separateFile) ≤ 200 :=
    (range _ _).mp (u.2.1 _ known.2.2)
  exact Nat.le_antisymm t.2 t.1

theorem payment :
    unpaid (record late [a,b]) = ⟨1800,2100⟩ ∧ firm (record late [a,b]) = 0 ∧
    potential (record late [a,b]) = 0 := ⟨rfl,rfl,rfl⟩

end Obligations.Audit.BookFilingIntersection
