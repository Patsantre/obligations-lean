import Audit.BatchCounterCredit
import Audit.BatchCounterJoint

namespace Obligations.Audit.BatchCounterCreditJoint
open BatchCounterCredit BatchCounterSeries BatchCounterBands BatchCounterTotals
open BatchCounterClosed BatchCounterArchive BatchCounterAsOf
open BatchSetoffSeries (File Case)
open BatchPayments BatchSettlement BatchIdentityFields
variable {I P Q R : Type} [DecidableEq P]
variable (f : File P Q R) (dir : Directory P) (a : Case P) (hs : List (Instruction P))
  (vs : List (Posting P)) (b : Discharge.Book String P)

def allCredits :=
  ∀ day, law b ⟨day,0⟩ (through day vs) ∧
    ∃ early, snapshot f dir hs day = some early ∧ law early ⟨day,0⟩ (through day vs)

theorem both (trace : follows f dir a [] 0 hs vs) (ok : acceptable f vs)
    (last : finalBook f dir hs = some b) : allCredits f dir hs vs b := by
  intro day
  obtain ⟨first,later,done,_,dates,ps⟩ :=
    BatchCounterWindow.splitAtDay day f dir a [] 0 0 hs vs trace ok.1
  rw [List.append_nil] at done
  rw [finalBook,done] at last
  cases last
  constructor
  · apply accounting
    apply support _ _ _ first _ dates ps
    intro x m
    exact (ChoiceLossBook.mem_append ..).mpr
      (.inl ((ChoiceLossBook.mem_append ..).mpr (.inr m)))
  · have front := restrict f dir a hs vs day [] 0 trace
    obtain ⟨_,_,le⟩ := BatchCounterPrefix.front vs day
    obtain ⟨rs,h,times,eq⟩ := archive f dir a [] 0 day _ _ front le
    rw [List.append_nil] at h
    refine ⟨addRows f.template.other rs,by rw [snapshot,finalBook,h]; rfl,?_⟩
    exact accounting _ _ _ (support _ _ _ rs
      (fun x m => (ChoiceLossBook.mem_append ..).mpr (.inl m)) times eq)

variable (src : BatchTiming.Source P) (cut : Surety.Moment) (s : Archive P)
  (req : I → Request P)

theorem consistent (ok : domain f dir a hs) (rs : List Answer) (x : Base I P)
    (base : BatchCounterJoint.joint f dir a hs src cut s req rs x vs b) :
    allCredits f dir hs vs b := by
  obtain ⟨_,_,zs,trace,valid⟩ := ok
  have eq := Option.some.inj (base.1.2.1.symm.trans (computed f dir a _ _ _ _ trace))
  subst zs
  exact both f dir a hs vs b trace valid base.2.1

theorem realizable (ok : domain f dir a hs)
    (h : (BatchSetoffLink.initial f src cut s req).admissible a) :
    ∃ ys y entries ledger, BatchCounterJoint.joint f dir a hs src cut s req ys y entries ledger ∧
      allCredits f dir hs entries ledger := by
  obtain ⟨ys,y,entries,ledger,joint⟩ :=
    BatchCounterJoint.realizable f dir a hs src cut s req ok h
  exact ⟨ys,y,entries,ledger,joint,consistent f dir a hs entries ledger src cut s req ok ys y joint⟩

end Obligations.Audit.BatchCounterCreditJoint
