import Audit.ArchiveDecision

/- Реконструкция для последовательных полных замен присуждения.
Акты перечислены от нового к старому. У каждого замещающего акта
явно указан предшественник. Дата известности не обозначает вступление в силу. -/
namespace Obligations.Audit.ArchiveRevisions
open ArchiveCalendar ArchiveDecision ArchiveInputs CourtAwardParagraphs CourtArchiveRealization
open Surety (Moment)

structure Act (K P : Type) where
  id : K
  replaces : Option K
  doc : Damages.PenaltyAward K P

variable {K P : Type} [DecidableEq K] [DecidableEq P]
variable (s : Source K P)

def install (v : Option (Act K P)) : Source K P :=
  {s with file := {s.file with penalty := v.map Act.doc}}

def read (r : Act K P) : Bool :=
  let v := install s (some r)
  let d : Observation := ⟨s.hearing.throughTime,r.doc.known,0⟩
  document v.hearing (d.fromFile v.file)

def chain : List (Act K P) → Bool
  | [] => true
  | r :: rs => read s r && decide (r.replaces = rs.head?.map Act.id) &&
      rs.all (fun q => decide (q.id ≠ r.id) && q.doc.known.before r.doc.known) && chain rs

def visible (t : Moment) (rs : List (Act K P)) :=
  rs.filter (fun r => !t.before r.doc.known)

def active (t : Moment) (rs : List (Act K P)) := (visible t rs).head?
def key (t : Moment) (rs : List (Act K P)) := (active t rs).map Act.id

def archive (rs : List (Act K P)) (d : Observation) :=
  install s (active d.known rs)

def checked (rs : List (Act K P)) (d : Observation) :=
  s.file.penalty.isNone && chain s (visible d.known rs) && check (archive s rs d) d

theorem future (r : Act K P) (rs : List (Act K P)) (d : Observation)
    (late : d.known.before r.doc.known = true) :
    checked s (r::rs) d = checked s rs d ∧ archive s (r::rs) d = archive s rs d ∧
    key d.known (r::rs) = key d.known rs := by
  simp [checked,archive,key,active,visible,List.filter,late]

theorem selected_mem (rs : List (Act K P)) (t : Moment) (r : Act K P)
    (e : active t rs = some r) : r ∈ rs ∧ t.before r.doc.known = false := by
  have m : r ∈ visible t rs := by
    unfold active at e
    cases v : visible t rs with
    | nil => simp_all
    | cons q qs => simp_all
  simpa [visible,List.mem_filter] using m

theorem prior (r : Act K P) (rs : List (Act K P)) (ok : chain s (r::rs) = true) :
    read s r = true ∧ r.replaces = rs.head?.map Act.id ∧
    (∀ q ∈ rs, q.id ≠ r.id ∧ q.doc.known.before r.doc.known = true) ∧ chain s rs = true := by
  simpa only [chain,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,and_assoc] using ok

theorem latest (rs : List (Act K P)) (t : Moment) (ok : chain s rs = true)
    (r : Act K P) (e : active t rs = some r) (q : Act K P) (m : q ∈ rs)
    (seen : t.before q.doc.known = false) : q = r ∨ q.doc.known.before r.doc.known = true := by
  induction rs with
  | nil => contradiction
  | cons a rs ih =>
    obtain ⟨_,_,earlier,tail⟩ := prior s a rs ok
    cases h : t.before a.doc.known with
    | false =>
      simp [active,visible,List.filter,h] at e
      subst r
      rcases List.mem_cons.mp m with rfl | k
      · exact .inl rfl
      · exact .inr (earlier _ k).2
    | true =>
      rcases List.mem_cons.mp m with rfl | k
      · simp [seen] at h
      · exact ih tail (by simpa [active,visible,List.filter,h] using e) k

theorem lookup (rs : List (Act K P)) (ok : chain s rs = true) (r : Act K P) (m : r ∈ rs) :
    rs.find? (fun v => decide (v.id = r.id)) = some r := by
  induction rs with
  | nil => contradiction
  | cons a rs ih =>
    obtain ⟨_,_,earlier,tail⟩ := prior s a rs ok
    rcases List.mem_cons.mp m with rfl | k
    · simp [List.find?]
    · have ne := Ne.symm (earlier _ k).1
      simp [List.find?,ne,ih tail k]

def version (rs : List (Act K P)) (id : Option K) :=
  id.bind (fun k => rs.find? (fun r => decide (r.id = k)))

theorem resolve (rs : List (Act K P)) (ok : chain s rs = true) (t : Moment) :
    version rs (key t rs) = active t rs := by
  unfold version key
  cases h : active t rs with
  | none => rfl
  | some r => exact lookup s rs ok r (selected_mem _ _ _ h).1

private theorem retain {α : Type} (p : α → Bool) (xs : List α) (h : ∀ x ∈ xs, p x = true) :
    xs.filter p = xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [List.filter,h a (.head _),ih (fun u m => h u (.tail _ m))]

theorem past (rs : List (Act K P)) (t : Moment) (ok : chain s rs = true) :
    chain s (visible t rs) = true := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨_,_,earlier,tail⟩ := prior s r rs ok
    cases h : t.before r.doc.known with
    | true => simpa [visible,List.filter,h] using ih tail
    | false =>
      have all : visible t rs = rs := by
        apply retain
        intro q m
        have lt := (earlier q m).2
        simp [Surety.Moment.before] at h lt ⊢
        omega
      simpa only [visible,List.filter,h,Bool.not_false,if_true] using
        (show chain s (r :: visible t rs) = true by rw [all]; exact ok)

theorem document_at (rs : List (Act K P)) (d : Observation) (r : Act K P)
    (e : active d.known rs = some r) :
    (d.fromFile (archive s rs d).file).file.penalty = some r.doc := by
  simp [archive,install,e,Observation.fromFile,Option.filter,(selected_mem _ _ _ e).2]

theorem read_iff (r : Act K P) :
    read s r = true ↔
      let v := install s (some r)
      let d : Observation := ⟨s.hearing.throughTime,r.doc.known,0⟩
      ((d.fromFile v.file).view v.hearing).readFiled (d.fromFile v.file).file =
        .ok r.doc.decision.awarded := by
  unfold read
  dsimp only
  rw [document_iff]
  have self : r.doc.known.before r.doc.known = false := by simp [Surety.Moment.before]
  simp only [Observation.fromFile,install,Option.map,Option.filter,self,Bool.not_false,if_true,
    Option.some.injEq,forall_eq']

end Obligations.Audit.ArchiveRevisions
