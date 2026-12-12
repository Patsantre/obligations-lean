import Obligations.GuaranteeCommencement
import Obligations.Consistency

namespace Obligations.Audit.GuaranteeReleaseConsistency
open Surety (Moment)
open IndependentGuarantee.Commencement Consistency

structure File (K P : Type) where
  history : History K P
  document : K
  parties : Parties P

variable [DecidableEq K] [DecidableEq P]

private def qualifies (h : File K P) (day : Nat) (e : Entry K P) : Bool :=
  e.verified && e.document = h.document && e.atTime.day ≤ day &&
    (e.sender = h.parties.issuer && e.recipient != h.parties.issuer &&
    (e.recipient = h.parties.beneficiary || e.recipient = h.parties.principal ||
      h.history.designated.contains e.recipient) &&
    (e.action = .dispatched || e.action = .handedOver))

private def earlier (current : Option Moment) (m : Moment) : Option Moment :=
  match current with
  | none => some m
  | some t => some (if m.before t then m else t)

private def scan (h : File K P) (day : Nat) (xs : List (Entry K P)) (start : Option Moment) :=
  xs.foldl (fun prior e => if qualifies h day e then earlier prior e.atTime else prior) start

private def byCut (current : Option Moment) (cut : Moment) : Bool :=
  current.any (fun m => !cut.before m)

private theorem earlier_by (current : Option Moment) (m cut : Moment) :
    byCut (earlier current m) cut = (byCut current cut || !cut.before m) := by
  cases current with
  | none => simp [byCut,earlier,Option.any]
  | some t =>
    cases first : m.before t <;> cases hm : cut.before m <;> cases ht : cut.before t <;>
      simp [byCut,Option.any,earlier,first,hm,ht] <;>
      simp [Moment.before] at first hm ht <;> omega

private theorem scan_by (h : File K P) (day : Nat) (xs : List (Entry K P)) (start : Option Moment)
    (cut : Moment) :
    byCut (scan h day xs start) cut = true ↔ byCut start cut = true ∨
      ∃ e ∈ xs, qualifies h day e = true ∧ cut.before e.atTime = false := by
  induction xs generalizing start with
  | nil => simp [scan]
  | cons e xs ih =>
    change byCut (scan h day xs (if qualifies h day e then earlier start e.atTime else start)) cut = true ↔ _
    rw [ih]
    cases he : qualifies h day e <;> simp [he,earlier_by,List.mem_cons,or_assoc]

private theorem scan_day (h : File K P) (day : Nat) (xs : List (Entry K P)) (start : Option Moment)
    (bound : ∀ t, start = some t → t.day ≤ day) :
    ∀ t, scan h day xs start = some t → t.day ≤ day := by
  induction xs generalizing start with
  | nil => exact bound
  | cons e _ ih =>
    apply ih
    intro t eq
    dsimp only at eq
    split at eq
    next yes =>
      have eDay : e.atTime.day ≤ day := by
        simp [qualifies] at yes
        exact yes.1.2
      cases start with
      | none => exact (Option.some.inj eq) ▸ eDay
      | some prev =>
        cases first : e.atTime.before prev <;> simp [earlier,first] at eq
        · exact eq ▸ (bound prev rfl)
        · exact eq ▸ eDay
    next => exact bound t eq

theorem release_result (h : File K P) (day : Nat)
    (complete : h.history.completeThrough = some (.endOfDay day)) :
    h.history.release h.document h.parties (.endOfDay day) =
      .ok (scan h day h.history.entries none) := by
  let query := When.endOfDay day
  let finish (found : Option Moment) : Except Issue (Option Moment) := do
    if let some t := found then
      let need := if (When.atMoment t).covers query then query else .atMoment t
      if !h.history.completeThrough.any (·.covers need) then throw .incomplete
      if ← (Stamp.exact t).reached query then return some t
    if !h.history.completeThrough.any (·.covers query) then throw .incomplete
    return none
  change finish (scan h day h.history.entries none) = _
  cases eq : scan h day h.history.entries none with
  | none => simp [finish,complete,query,When.covers,When.day,Option.any,pure,Except.pure,bind,Except.bind]
  | some t =>
    have bound := scan_day h day h.history.entries none (by intro m hm; contradiction) t eq
    have covers : query.covers (.atMoment t) = true := by
      by_cases same : day = t.day <;> simp [query,When.covers,When.day,same] <;> omega
    have self : query.covers query = true := by simp [query,When.covers,When.day]
    have arrived : (Stamp.exact t).reached query = .ok true := by
      by_cases same : t.day = day <;> simp [query,Stamp.exact,Stamp.reached,When.day,same] <;> omega
    cases need : (When.atMoment t).covers query <;>
      simp [finish,complete,Option.any,need,covers,self,arrived,pure,Except.pure,bind,Except.bind]


inductive Finding where
  | recorded (t : Option Moment)
  | releasedBy (t : Moment)
  | stillUnreleased (t : Moment)

private def evidenceBy (h : File K P) (day : Nat) (cut : Moment) : Prop :=
  ∃ e ∈ h.history.entries, qualifies h day e = true ∧ cut.before e.atTime = false

def model : Model (File K P) Unit Unit Unit Finding (Option Moment) where
  admissible a := a.history.history.completeThrough = some (.endOfDay a.cut.day)
  possible a o := ∀ t, byCut o t = true ↔ evidenceBy a.history a.cut.day t
  derives a _ _ f := let h := a.history
    match f with
    | .recorded value => h.history.release h.document h.parties (.endOfDay a.cut.day) = .ok value
    | .releasedBy t => evidenceBy h a.cut.day t
    | .stillUnreleased t => ¬ evidenceBy h a.cut.day t
  satisfies o _ f := match f with
    | .recorded value => o = value
    | .releasedBy t => byCut o t = true
    | .stillUnreleased t => byCut o t ≠ true
  gap _ _ := False

theorem dispatch_realizable : JointlyRealizable (model (K := K) (P := P)) := by
  intro a complete
  let h := a.history
  let day := a.cut.day
  have timeline (t : Moment) : byCut (scan h day h.history.entries none) t = true ↔ evidenceBy h day t := by
    simpa [byCut,Option.any,evidenceBy] using scan_by h day h.history.entries none t
  refine ⟨_,timeline,?_⟩
  intro _ _ f rule
  cases f with
  | recorded value => exact Except.ok.inj ((release_result h day complete).symm.trans rule)
  | releasedBy t => exact (timeline t).mpr rule
  | stillUnreleased t => exact fun yes => rule ((timeline t).mp yes)

theorem dispatch_compatible : Compatible (model (K := K) (P := P)) :=
  joint_implies_compatible _ dispatch_realizable

end Obligations.Audit.GuaranteeReleaseConsistency
