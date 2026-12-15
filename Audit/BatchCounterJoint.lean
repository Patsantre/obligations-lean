import Audit.BatchCounterAsOf

namespace Obligations.Audit.BatchCounterJoint
open Consistency Composition BatchPayments BatchSettlement BatchIdentityFields
open BatchCounterSeries BatchCounterBands BatchCounterClosed BatchCounterAsOf
open BatchSetoffSeries (File Case)
variable {I P Q R : Type} [DecidableEq P]
variable (f : File P Q R) (dir : Directory P) (a : Case P) (hs : List (Instruction P))
  (src : BatchTiming.Source P) (cut : Surety.Moment) (s : Archive P)
  (req : I → Request P)

def joint (rs : List Answer) (x : Base I P) (vs : List (Posting P)) (b : Discharge.Book String P) :=
  BatchCounterBook.result f dir a hs rs x vs src cut s req ∧
  finalBook f dir hs = some b ∧ views f dir hs vs b

theorem extend (ok : domain f dir a hs) (rs : List Answer) (x : Base I P) (vs : List (Posting P))
    (base : BatchCounterBook.result f dir a hs rs x vs src cut s req) :
    ∃ b, joint f dir a hs src cut s req rs x vs b := by
  obtain ⟨_,_,entries,trace,valid⟩ := ok
  have eq := Option.some.inj (base.2.1.symm.trans (computed f dir a _ _ _ _ trace))
  subst entries
  obtain ⟨b,h,daily⟩ := compatible f dir a hs vs trace valid
  exact ⟨b,base,h,daily⟩

theorem realizable (ok : domain f dir a hs)
    (h : (BatchSetoffLink.initial f src cut s req).admissible a) :
    ∃ ys y entries b, joint f dir a hs src cut s req ys y entries b := by
  obtain ⟨ys,y,entries,base⟩ := BatchCounterBook.realizable f dir a hs src cut s req ok h
  exact ⟨ys,y,entries,extend f dir a hs src cut s req ok ys y entries base⟩

theorem unique {rs ts : List Answer} {x y : Base I P} {vs ws : List (Posting P)}
    {b c : Discharge.Book String P}
    (one : joint f dir a hs src cut s req rs x vs b)
    (two : joint f dir a hs src cut s req ts y ws c) :
    (rs,x,vs,b) = (ts,y,ws,c) := by
  have key := BatchCounterBook.unique f dir a hs rs x vs src cut s req ts y ws one.1 two.1
  obtain ⟨r,j⟩ := Prod.mk.inj key
  obtain ⟨u,v⟩ := Prod.mk.inj j
  rw [r,u,v,Option.some.inj (one.2.1.symm.trans two.2.1)]

end Obligations.Audit.BatchCounterJoint
