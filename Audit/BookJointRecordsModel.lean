import Audit.BookJointRecordsCheck
namespace Obligations.Audit.BookJointRecords
open PaymentAllocation BookImpute BookSeller BookLodgeClaims BookLodgeScale
open BookEarlySale (Edit awardDue awardData allocation)
open PersonalLiquidationConsistency (Sequence)
open BookLodgeTrace (File Stage)
open Consistency Composition
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

open BookLodgeTrace (trace good valid_iff credited)

def balance (h : Dossier) (s : Stage) :=
  (due h).total - credited s h.file.principal

def baseline (h : Dossier) : Record :=
  match trace h.file.lodged .held h.file.events with
  | none => .credit 0 150
  | some s => .band .total (balance h s) (balance h s) 1

theorem balance105 (h : Dossier) (c : Context) (u : Outcome) (a : valid h c u) :
    good h.file u.answer.result.phase ∧
    u.answer.result.due.total = u.answer.multiplier * balance h u.answer.result.phase := by
  have cs := ((refined105 ..).mp a.2).2.2.2.2.2
  obtain ⟨_,_,⟨o,_,ok⟩,⟨q,run,last,phase,_⟩,eq,_⟩ := cs
  refine ⟨(valid_iff (rescale u.answer.multiplier h.file) _).mp ⟨q,run,phase,last⟩,?_⟩
  have sum := conserve _ _ _ _ u.answer.result.phase ok
  rw [← eq,sumUnits] at sum
  change u.answer.result.due.total + credited u.answer.result.phase
    (u.answer.multiplier * h.file.principal) = u.answer.multiplier * (due h).total at sum
  unfold balance
  rw [Nat.mul_sub_left_distrib]
  have same : credited u.answer.result.phase (u.answer.multiplier * h.file.principal) =
      u.answer.multiplier * credited u.answer.result.phase h.file.principal := by
    by_cases back : u.answer.result.phase = .returned <;> simp [credited,back]
  rw [same] at sum
  rw [← sum,Nat.add_sub_cancel]

theorem baseline105 (h : Dossier) (c : Context) (u : Outcome) (a : valid h c u) :
    accepts h (baseline h) u = true := by
  obtain ⟨g,eq⟩ := balance105 h c u a
  rw [baseline,g.2.1]
  simp [accepts,inside,amount,eq]

def closing (h : Dossier) (c : Context) : Assessment Context Unit :=
  ⟨c,⟨h.file.asOf,0⟩,⟨h.file.asOf,0⟩,()⟩

def model (h : Dossier) (qs : List Record) : Model Context Unit Record Unit Record Outcome where
  admissible a := a = closing h a.history
  possible a := possible h a.history
  derives _ source _ q := source ∈ baseline h :: qs ∧ source = q
  satisfies u _ q := accepts h q u = true
  gap _ _ := False

def standard : Context := ⟨false,false,true,true,.deathFirst⟩
variable (h : Dossier) (qs : List Record)

theorem witness105 (c : Context) (u : Outcome) :
    Witness (model h qs) (closing h c) u ↔ possible h c u ∧ agrees h qs u := by
  constructor
  · rintro ⟨a,laws⟩
    exact ⟨a,fun q m => laws q () q ⟨.tail _ m,rfl⟩⟩
  rintro ⟨a,all⟩
  refine ⟨a,?_⟩
  rintro source _ q ⟨m,rfl⟩
  rcases List.mem_cons.mp m with rfl|mem
  · exact baseline105 _ _ _ a.1
  exact all _ mem

theorem joint105 :
    JointlyRealizable (model h qs) ↔ explain h qs = none := by
  constructor
  · intro all
    obtain ⟨u,w⟩ := all (closing h standard) rfl
    exact (explain105 ..).mpr ⟨u,(witness105 ..).mp w⟩
  intro ok a hcut
  obtain ⟨u,g⟩ := (explain105 h a.history qs).mp ok
  refine ⟨u,?_⟩
  change a = closing h a.history at hcut
  exact (show Witness (model h qs) a u by
    have same := (witness105 h qs a.history u).mpr g
    exact Eq.mp (congrArg (fun z => Witness (model h qs) z u) hcut.symm) same)

def pairs (h : Dossier) (qs : List Record) :=
  let all := baseline h :: qs
  all.all (fun q => all.all fun r => (explain h [q,r]).isNone)

theorem compatible105 :
    Compatible (model h qs) ↔ pairs h qs = true := by
  have none (v : Option (List Record)) : v.isNone = true ↔ v = none := by cases v <;> simp
  simp only [pairs,List.all_eq_true,none]
  constructor
  · intro all q m r n
    obtain ⟨u,a,b,d⟩ := all (closing h standard) rfl q r () q r ⟨m,rfl⟩ ⟨n,rfl⟩
    apply (explain105 h standard _).mpr
    refine ⟨u,a,?_⟩
    intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl
    · exact b
    exact d
  rintro test a _ _ _ _ q r ⟨m,rfl⟩ ⟨n,rfl⟩
  obtain ⟨u,x,all⟩ := (explain105 h a.history _).mp (test _ m _ n)
  exact ⟨u,x,all _ (.head _),all _ (.tail _ (.head _))⟩

end Obligations.Audit.BookJointRecords
