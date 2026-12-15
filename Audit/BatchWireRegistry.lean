import Audit.BatchWireAgreement

namespace Obligations.Audit.BatchWireRegistry
open Consistency Composition WireConsistency BatchTimeline BatchPayments BatchWires
open BatchSettlement BatchIdentityFields BatchWireAgreement
open Surety (Moment)
variable {I P : Type} [DecidableEq P]
variable (s : Archive P) (req : I → Request P) (cut : Moment)
  (reading : Reading) (reg : Register P) (docs : List String)
  (a : Assessment (BatchParagraphs.Input P) Unit) (rs : List Answer)

def prior (n : Nat) :=
  updateBook a.history.1 ((events reading cut.day reg docs).take n) (rs.take n)

def aligned := ∀ n k day, (rows reading cut.day reg docs).get? n = some (k,day) →
  matchesOpening (reg.lookup k) day a.history.2 (prior cut reading reg docs a rs n)

def reports := ∀ n k day, (rows reading cut.day reg docs).get? n = some (k,day) →
  ∃ r, rs.get? n = some r ∧ joint (reg.lookup k) reading cut.day day a.history.2
    (prior cut reading reg docs a rs n) r

def base := BatchChronology.model s req cut (events reading cut.day reg docs)

def model :=
  let m := base s req cut reading reg docs
  {m with
    admissible := fun b => m.admissible b ∧ complete reading reg docs ∧
      ∀ xs, replay b.history.2 b.history.1 (events reading cut.day reg docs) = some xs →
        aligned cut reading reg docs b xs
    possible := fun b y => m.possible b y ∧ complete reading reg docs ∧
      aligned cut reading reg docs b y.1 ∧ reports cut reading reg docs b y.1}

theorem extract (x : Base I P) (w : Witness (base s req cut reading reg docs) a (rs,x))
    (check : aligned cut reading reg docs a rs) : reports cut reading reg docs a rs := by
  intro n k day hit
  have item : (events reading cut.day reg docs).get? n = some (event (reg.lookup k) day) := by
    rw [events,List.get?_map,hit]
    rfl
  have path := w.1.2.1
  obtain ⟨r,index,ok⟩ := BatchTimeline.at_index _ _ _ _ _ path n item
  have mem : (k,day) ∈ rows reading cut.day reg docs := by
    obtain ⟨h,eq⟩ := List.get?_eq_some.mp hit
    exact eq ▸ List.get_mem _ n h
  have date := (rows_iff ..).mp mem
  exact ⟨r,index,agree _ _ _ _ _ _ _ (check n k day hit) ok ((visible_iff ..).mpr date.2)⟩

theorem exact (x : Base I P) :
    Witness (model s req cut reading reg docs) a (rs,x) ↔
      Witness (base s req cut reading reg docs) a (rs,x) ∧
        complete reading reg docs ∧ aligned cut reading reg docs a rs := by
  constructor
  · rintro ⟨⟨old,known,checked,_⟩,laws⟩
    exact ⟨⟨old,laws⟩,known,checked⟩
  · rintro ⟨w,known,checked⟩
    exact ⟨⟨w.1,known,checked,extract _ _ _ _ _ _ _ _ _ w checked⟩,w.2⟩

theorem realizable : JointlyRealizable (model s req cut reading reg docs) := by
  rintro b ⟨valid,known,checked⟩
  obtain ⟨⟨ys,x⟩,w⟩ := BatchChronology.realizable s req cut (events reading cut.day reg docs) b valid
  have run := ((BatchChronology.exact ..).mp w).2.1
  exact ⟨(ys,x),(exact s req cut reading reg docs b ys x).mpr ⟨w,known,checked ys run⟩⟩

theorem determined (x y : List Answer × Base I P)
    (u : Witness (model s req cut reading reg docs) a x)
    (v : Witness (model s req cut reading reg docs) a y) : x = y :=
  BatchChronology.determined s req cut (events reading cut.day reg docs) a x y ⟨u.1.1,u.2⟩ ⟨v.1.1,v.2⟩

theorem source_gap (id : String) (mem : id ∈ ids reg docs)
    (same : (reg.lookup id).wire.payerBank = (reg.lookup id).wire.creditorBank) :
    (bank (s := (reg.lookup id).sales)).gap (view (reg.lookup id) .sarbash cut.day) .date ∧
    (∀ x, ¬ Witness (model s req cut .sarbash reg docs) a x) ∧
    legalDay (reg.lookup id).wire .plenum54 = some (reg.lookup id).wire.creditedToCreditorAccount := by
  obtain ⟨g,p⟩ := withinBank_readings _ same
  exact ⟨g,fun _ w => w.1.2.1 id mem g,p⟩

end Obligations.Audit.BatchWireRegistry
