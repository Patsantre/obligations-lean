import B5Review

namespace B5
open Obligations Obligations.Audit Trial272 SubjectB.Dockets

def vectorOf (p : Trial) (v : Input) : Vector :=
  [bit (p.key == v.history.1),v.cut.day,v.cut.withinDay,
    v.knownThrough.day,v.knownThrough.withinDay,v.reading] ++ v.history.2

def frame (p : Trial) : Frame :=
  let cases := p.docket.map (vectorOf p)
  let size := (cases.headD []).length
  (List.range size).map fun i => (cases.filterMap (·.get? i)).eraseDups

inductive Stop where
  | malformed | outside | impossible | unlinked | badPosting | horizon
  | technical | invariant | different | unresolved | refused | single | several
  deriving DecidableEq, Repr

def Stop.id : Stop → Nat
  | .malformed => 0 | .outside => 1 | .impossible => 2 | .unlinked => 3
  | .badPosting => 4 | .horizon => 5 | .technical => 6 | .invariant => 7
  | .different => 8 | .unresolved => 9 | .refused => 10 | .single => 11 | .several => 12

/-- Диагностика на границе вопроса. Никакой код причины здесь
не означает отказ в удовлетворении заявленного требования. -/
def Intake.breach (i : Intake) : Option Stop :=
  if i.wire == .untested then some .outside
  else if i.wire != .inside then some .malformed
  else if !i.impossible.isEmpty then some .impossible
  else if i.incompatible.contains 23 then some .unlinked
  else if !i.incompatible.isEmpty then some .badPosting
  else if i.notes.contains 41 then some .horizon
  else none

def flags (n : Nat) (p : Trial) (v : Vector) (rows : Outcomes) : Vector :=
  rows.map fun r => bit (r.length == p.width) + 2*bit (bookCheck n p v r)

def packet (i : Intake) (s : Stop) (f g : Vector) (a b : Outcomes) : Outcomes :=
  i.toRows ++ [[s.id,a.length,b.length],f,g] ++ a ++ b

/-- Это сравнение записей. Даже одна строка может содержать явный
пробел и служебные значения. Для отдельного вывода нужна проекция. -/
def status (n : Nat) (i : Intake) (a b : Outcomes) (f g : Vector) : Stop :=
  if a.isEmpty || b.isEmpty then .technical
  else if !(f ++ g).all (· == 3) then .invariant
  else if a != b then .different
  else if a.length > 1 then .several
  else if i.notes.contains 43 || i.notes.contains 42 || i.notes.contains 31 then .unresolved
  else if n == 140 && (a.headD []).head? == some 3 then .refused
  else .single

def process (n : Nat) (p : Trial) (allow : Frame) (v : Vector) (original : Outcomes) : Outcomes :=
  let i := intake n allow v
  match i.breach with
  | some reason => packet i reason [] [] [] []
  | none =>
    match original with
    | _::(na::_)::_::rows =>
      let a := (applied n p v (rows.take na)).eraseDups
      let b := (compareBill n p v (rows.drop na)).eraseDups
      let f := flags n p v a
      let g := flags n p v b
      packet i (status n i a b f g) f g a b
    | _ => packet i .technical [] [] [] []

def rerun (n : Nat) (p : Trial) (v : Vector) : Outcomes :=
  process n p (frame p) v (inspect p v)

def paired (n : Nat) (p : Trial) (domain : Frame) (vs : List Vector) (raw : List Outcomes) :=
  (List.zip vs raw).map fun z => process n p domain z.1 z.2

theorem link (n : Nat) (p : Trial) (domain : Frame) (vs : List Vector) (obs answer : List Outcomes)
    (source : frame p = domain) (original : vs.map (inspect p) = obs)
    (calculation : paired n p domain vs obs = answer) :
    vs.map (rerun n p) = answer := by
  rw [← calculation,← original,← source]
  clear calculation original
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.map_cons]
    exact congrArg (List.cons (rerun n p v)) ih

def rawAndExamined : Vector → (Outcomes × Outcomes)
  | i::v =>
    match JointFive.Replay.compared.get? i with
    | some (_,p) =>
      let obs := inspect p v
      (obs,process (i+1) p (frame p) v obs)
    | none => ([],[])
  | [] => ([],[])

theorem noConcealedFact (n : Nat) (p : Trial) (allow : Frame) (v : Vector)
    (s : Stop) (h : (intake n allow v).breach = some s) (left right : Outcomes) :
    process n p allow v left = process n p allow v right ∧
    process n p allow v left = packet (intake n allow v) s [] [] [] [] := by
  simp [process,h]

theorem noGuessFromShortInput (n : Nat) (p : Trial) (allow : Frame) (v : Vector)
    (h : v.length < allow.length) (raw : Outcomes) :
    process n p allow v raw = packet {wire := .incomplete} .malformed [] [] [] [] := by
  have hx : region allow v = .incomplete := by simp [region,h]
  have hy : intake n allow v = {wire := .incomplete} := by simp [intake,hx]
  simp only [process,hy]
  rfl
end B5
