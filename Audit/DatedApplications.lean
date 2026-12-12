import Audit.ParagraphSources

namespace Obligations.Audit.ParagraphSources.Applications
open Consistency Composition
open Surety (Moment)

variable {I H R O : Type} (apps : Applications I H R O)
  (date : I → Moment) (domain : Assessment H R → Prop) (possible : Assessment H R → O → Prop)

/-- Событие может предшествовать общей дате оценки. Все применения видят
одинаковый горизонт сведений. Дата события входит в предметную проекцию. -/
def atDate (i : I) (a : Assessment H R) :=
  { (apps.part i).inputs a with cut := date i }

def datedPart (i : I) : Family.Part H R O :=
  let p := apps.part i
  let m := p.localModel
  {p with localModel := {m with
    admissible := fun a => m.admissible {a with cut := date i}
    possible := fun a => m.possible {a with cut := date i}
    derives := fun a => m.derives {a with cut := date i}
    gap := fun a => m.gap {a with cut := date i}}}

def dated :=
  Family.model (apps.datedPart date)
    (fun a => domain a ∧ ∀ i, (apps.part i).applies a →
      (apps.part i).localModel.admissible (apps.atDate date i a)) possible

theorem dated_iff (a : Assessment H R) (o : O) :
    Witness (apps.dated date domain possible) a o ↔ possible a o ∧
    ∀ i, (apps.part i).applies a →
      Witness (apps.part i).localModel (apps.atDate date i a) ((apps.part i).outcome o) :=
  Family.witness_iff ..

theorem dated_gap (a : Assessment H R) (i : I) (c : (apps.part i).Claim) :
    (apps.dated date domain possible).gap a ⟨i,c⟩ ↔ (apps.part i).applies a ∧
      (apps.part i).localModel.gap (apps.atDate date i a) c := Iff.rfl

theorem dated_local (a : Assessment H R)
    (valid : (apps.dated date domain possible).admissible a)
    (i : I) (use : (apps.part i).applies a) :
    ∃ o, Witness (apps.part i).localModel (apps.atDate date i a) o :=
  apps.local_realizable i _ (valid.2 i use)

end Obligations.Audit.ParagraphSources.Applications
