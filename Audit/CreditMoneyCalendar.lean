import Audit.CreditMoneyAllKeys

namespace Obligations.Audit.CreditMoneyCalendar
open CreditMoneyCatalog CreditMoneyAllKeys CreditMoneyVerdict CreditMoneyLinked
open BatchCounterSeries BatchCounterBands BatchCounterAsOf BatchCounterCreditJoint
open BatchCounterTotals (through)
open BatchSetoffSeries (File Case)
open Discharge
open CreditMoneyRegistry (Reading)

inductive View where
  | full
  | asOf

variable {P Q R I : Type} [DecidableEq P]
variable (f : File P Q R) (dir : Directory P) (hs : List (Instruction P))
  (vs : List (Posting P)) (b : Book String P)
  (law : allCredits f dir hs vs b)

noncomputable def day (valid : allCredits f dir hs vs b) (mode : View) (n : Nat) : Slice P :=
  match mode with
  | .full => ⟨b,⟨n,0⟩,through n vs,(valid n).1⟩
  | .asOf =>
    let e := (valid n).2
    ⟨Classical.choose e,⟨n,0⟩,through n vs,(Classical.choose_spec e).2⟩

theorem generated (mode : View) (n : Nat) (valid : allCredits f dir hs vs b) :
    source f dir hs vs b (day f dir hs vs b valid mode n) := by
  cases mode
  · exact ⟨rfl,rfl,.inl rfl⟩
  exact ⟨rfl,rfl,.inr (Classical.choose_spec (valid n).2).1⟩

theorem snapshot_eq (valid : allCredits f dir hs vs b) (n : Nat) (z : Slice P)
    (t : z.time = ⟨n,0⟩) (posts : z.posts = through n vs)
    (book : snapshot f dir hs n = some z.book) : day f dir hs vs b valid .asOf n = z := by
  have eq := Option.some.inj ((Classical.choose_spec (valid n).2).1.symm.trans book)
  cases z
  simp only [day,Slice.mk.injEq]
  exact ⟨eq,t.symm,posts.symm⟩

def completeCase (a : Case P) (valid : allCredits f dir hs vs b) :=
  ∀ (mode : View) (s : Reading) (n : Nat) (ns : List Nat),
    let make := day f dir hs vs b valid mode
    validate s (make n) (ns.map make) = none ↔
      common f dir a hs vs s (make n) (ns.map make)

theorem calendar (a : Case P) (valid : allCredits f dir hs vs b)
    (link : linked f dir a hs vs b) : completeCase f dir hs vs b a valid := by
  intro mode s n ns make
  apply CreditMoneyAllKeys.exact _ _ _ _ _ _ link
  intro z m
  rcases List.mem_cons.mp m with rfl|e
  · exact generated _ _ _ _ _ _ _ valid
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp e
  exact generated _ _ _ _ _ _ _ valid

open BatchPayments BatchSettlement BatchIdentityFields

theorem realizable (a : Case P) (src : BatchTiming.Source P) (cut : Surety.Moment) (s : Archive P)
    (req : I → Request P) (ok : domain f dir a hs)
    (h : (BatchSetoffLink.initial f src cut s req).admissible a) :
    ∃ answers base entries ledger, BatchCounterJoint.joint f dir a hs src cut s req
      answers base entries ledger ∧
      ∃ valid : allCredits f dir hs entries ledger,
        completeCase f dir hs entries ledger a valid := by
  obtain ⟨answers,base,entries,ledger,w,valid,link⟩ :=
    CreditMoneyLinked.realizable f dir a hs src cut s req ok h
  exact ⟨answers,base,entries,ledger,w,valid,calendar _ _ _ _ _ a valid link⟩

end Obligations.Audit.CreditMoneyCalendar
