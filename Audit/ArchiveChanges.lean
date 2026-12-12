import Audit.ArchiveRevisions

/- Реконструкция. Суммы в одном эпизоде. Частичная замена сохраняет
остаток прежнего присуждения. Отмена открывает отдельный период без акта. -/
namespace Obligations.Audit.ArchiveChanges
open ArchiveCalendar ArchiveDecision ArchiveInputs CourtAwardParagraphs
open Surety (Moment)

inductive Change (K P : Type) where
  | award (doc : Damages.PenaltyAward K P)
  | partialAward (removed added : Nat) (doc : Damages.PenaltyAward K P)
  | vacate (known : Moment)

structure Entry (K P : Type) where
  id : K
  previous : Option K
  change : Change K P

variable {K P T : Type}

def Entry.doc (e : Entry K P) :=
  match e.change with
  | .award d | .partialAward _ _ d => some d
  | .vacate _ => none

def Entry.known (e : Entry K P) :=
  match e.change with
  | .award d | .partialAward _ _ d => d.known
  | .vacate t => t

def previousDoc (es : List (Entry K P)) := es.head?.bind Entry.doc

def step (es : List (Entry K P)) : Change K P → Bool
  | .award _ => true
  | .vacate _ => (previousDoc es).isSome
  | .partialAward old new d =>
    match previousDoc es with
    | none => false
    | some p => decide (0 < old ∧ old < p.decision.awarded ∧
        d.decision.awarded + old = p.decision.awarded + new)

theorem partial_iff (es : List (Entry K P)) (old new : Nat) (d : Damages.PenaltyAward K P) :
    step es (.partialAward old new d) = true ↔
      ∃ p, previousDoc es = some p ∧ 0 < old ∧ ∃ retained, 0 < retained ∧
        p.decision.awarded = retained + old ∧ d.decision.awarded = retained + new := by
  cases h : previousDoc es with
  | none => simp [step,h]
  | some p =>
    simp [step,h]
    intro _
    constructor
    · rintro ⟨b,c⟩
      exact ⟨p.decision.awarded-old,by omega⟩
    · rintro ⟨r,b,c,e⟩
      omega

variable [DecidableEq K] [DecidableEq P]
variable (s : Source K P)

def verified (e : Entry K P) :=
  match e.doc with
  | none => true
  | some d => ArchiveRevisions.read s ⟨e.id,e.previous,d⟩

def chain : List (Entry K P) → Bool
  | [] => true
  | e :: es => verified s e && step es e.change && decide (e.previous = es.head?.map Entry.id) &&
      es.all (fun q => decide (q.id ≠ e.id) && q.known.before e.known) && chain es

theorem prior (e : Entry K P) (es : List (Entry K P)) (ok : chain s (e::es) = true) :
    verified s e = true ∧ step es e.change = true ∧ e.previous = es.head?.map Entry.id ∧
    (∀ q ∈ es, q.id ≠ e.id ∧ q.known.before e.known = true) ∧ chain s es = true := by
  simpa only [chain,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,and_assoc] using ok

def active (t : Moment) : List (Entry K P) → Option (Entry K P)
  | [] => none
  | e :: es => if t.before e.known then active t es else some e

def key (es : List (Entry K P)) (t : Moment) := (active t es).map Entry.id

def install (e : Option (Entry K P)) : Source K P :=
  {s with file := {s.file with penalty := e.bind Entry.doc}}

variable (es : List (Entry K P))

def lookup (k : Option K) := k.bind fun id => es.find? (fun e => decide (e.id = id))
def source (k : Option K) := install s (lookup es k)
def view (d : Observation) := install s (active d.known es)

theorem picked (t : Moment) (e : Entry K P) (h : active t es = some e) :
    e ∈ es ∧ t.before e.known = false := by
  induction es with
  | nil => contradiction
  | cons q qs ih =>
    rw [active] at h
    split at h
    · exact ⟨.tail _ (ih h).1,(ih h).2⟩
    · cases h; exact ⟨.head _,by simp_all⟩

theorem latest (ok : chain s es = true) (t : Moment) (e : Entry K P)
    (h : active t es = some e) (q : Entry K P) (m : q ∈ es)
    (seen : t.before q.known = false) : q = e ∨ q.known.before e.known = true := by
  induction es with
  | nil => contradiction
  | cons a xs ih =>
    obtain ⟨_,_,_,earlier,tail⟩ := prior s a xs ok
    rw [active] at h
    split at h
    · rcases List.mem_cons.mp m with rfl | k
      · simp_all
      · exact ih tail h k
    · cases h
      rcases List.mem_cons.mp m with rfl | k
      · exact .inl rfl
      · exact .inr (earlier _ k).2

theorem lookup_ok (ok : chain s es = true) (e : Entry K P) (m : e ∈ es) :
    lookup es (some e.id) = some e := by
  induction es with
  | nil => contradiction
  | cons q qs ih =>
    obtain ⟨_,_,_,earlier,tail⟩ := prior s q qs ok
    rcases List.mem_cons.mp m with rfl | k
    · simp [lookup,List.find?]
    · have h := ih tail k
      simpa [lookup,List.find?,Ne.symm (earlier _ k).1] using h

theorem resolve (ok : chain s es = true) (d : Observation) :
    source s es (key es d.known) = view s es d := by
  unfold source key view
  cases h : active d.known es with
  | none => rfl
  | some e => rw [Option.map,lookup_ok s es ok e (picked _ _ _ h).1]

theorem future (e : Entry K P) (d : Observation) (late : d.known.before e.known = true) :
    key (e::es) d.known = key es d.known ∧ view s (e::es) d = view s es d := by
  simp [key,view,active,late]

theorem reopened (id : K) (parent : Option K) (time : Moment) (d : Observation)
    (seen : d.known.before time = false) :
    let more := Entry.mk id parent (.vacate time) :: es
    key more d.known = some id ∧ view s more d = install s none ∧
      current (view s more d) d =
        if check (install s none) d then some (CourtArchiveRealization.courtRange s.hearing) else none := by
  simp [key,view,active,Entry.known,seen,install,Entry.doc,current,Observation.fromFile,Option.filter]

def full (r : ArchiveRevisions.Act K P) : Entry K P := ⟨r.id,r.replaces,.award r.doc⟩

private theorem map_all {α β : Type} (xs : List α) (f : α → β) (p : β → Bool) :
    (xs.map f).all p = xs.all (fun x => p (f x)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.map,List.all,ih]

theorem full_chain (rs : List (ArchiveRevisions.Act K P)) :
    chain s (rs.map full) = ArchiveRevisions.chain s rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have head : (rs.map full).head?.map Entry.id = rs.head?.map ArchiveRevisions.Act.id := by
      cases rs <;> rfl
    rw [List.map,chain,ArchiveRevisions.chain,ih,head,map_all]
    rw [show step (rs.map full) (full r).change = true from rfl,Bool.and_true]
    rfl

theorem full_view (rs : List (ArchiveRevisions.Act K P)) (d : Observation) :
    view s (rs.map full) d = ArchiveRevisions.archive s rs d := by
  have eq : active d.known (rs.map full) = (ArchiveRevisions.active d.known rs).map full := by
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      rw [List.map,active,ih]
      cases h : d.known.before r.doc.known <;>
        simp [ArchiveRevisions.active,ArchiveRevisions.visible,List.filter,full,Entry.known,h]
  unfold view ArchiveRevisions.archive
  rw [eq]
  cases ArchiveRevisions.active d.known rs <;> rfl

end Obligations.Audit.ArchiveChanges
