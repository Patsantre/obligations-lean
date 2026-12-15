import Audit.TransferReplay

namespace Obligations.Audit.TransferArchive
open ClaimTransfer Priority TransferPriority TransferReplay TransferAsOf
open TransferCommon (Outcome)
open Surety (Moment)
variable {P : Type} [DecidableEq P]

/-- Выводы остаются доступны независимо, даже если для общего ответа
не хватает оценки погашения или сведений об осведомлённости. -/
def material (k : Case P) (seen : Moment) : Case P :=
  let c := k.contest
  {k with contest := {c with
    evidence := c.evidence.filter (fun f => !seen.before f.knownOn)
    facts := c.facts.filter (fun f => !seen.before f.provedOn)}}

def read (k : Case P) (seen : Moment) : Except Gap (Outcome P) :=
  match replay k seen with
  | .error e => .error e
  | .ok h =>
    match position k.contest k.row.time seen, risk k.contest k.row k.row.time seen with
    | .ok (some p),.ok (some x) => .ok ⟨splitFor p h.input.first,x,answer h⟩
    | _,_ => .error .mismatch

theorem readOk (k : Case P) (seen : Moment) (h : TransferCommon.History P)
    (got : replay k seen = .ok h) :
    ∃ o, read k seen = .ok o ∧ outcome k seen o := by
  obtain ⟨src,p,x,good⟩ := (replay_iff ..).mp got
  have w := assemble _ _ _ _ _ good
  obtain ⟨_,_,_,_,_,_,_,pos,_,_,_,_,rx,_⟩ := good
  have c : h.contest = k.contest := congrArg TransferCommon.History.contest src
  have r : h.row = k.row := congrArg TransferCommon.History.row src
  change position h.contest k.row.time seen = .ok (some p) at pos
  change risk h.contest h.row k.row.time seen = .ok (some x) at rx
  rw [c,r] at rx
  rw [c] at pos
  exact ⟨_,by simp only [read,got,pos,rx],h,src,w⟩

theorem read_iff (k : Case P) (seen : Moment) (o : Outcome P) :
    read k seen = .ok o ↔ outcome k seen o := by
  cases e : replay k seen with
  | error gap =>
    constructor
    · simp [read,e]
    rintro ⟨h,s,w⟩
    have eq := (recover _ _ _ _ s w).symm.trans e
    contradiction
  | ok h =>
    obtain ⟨x,eq,ok⟩ := readOk _ _ _ e
    rw [eq,Except.ok.injEq]
    exact ⟨fun same => same ▸ ok,fun y => one _ _ _ _ ok y⟩

theorem error_iff (k : Case P) (seen : Moment) (e : Gap) :
    read k seen = .error e ↔ replay k seen = .error e := by
  cases g : replay k seen with
  | error err => simp [read,g]
  | ok h =>
    obtain ⟨o,eq,_⟩ := readOk _ _ _ g
    simp [eq]

structure EntryAt (P : Type) where
  balance : Except Problem (Option (Standing P))
  allocation : Except Problem (Option (Risk String P))
  combined : Except Gap (Outcome P)

def record (k : Case P) (seen : Moment) : EntryAt P :=
  let v := material k seen
  ⟨position v.contest k.row.time seen,risk v.contest v.row k.row.time seen,read v seen⟩

def add (k : Case P) (d : List (DebtorFinding String P)) (f : List (Knowledge String P)) :=
  {k with contest := {k.contest with
    evidence := k.contest.evidence ++ d
    facts := k.contest.facts ++ f}}

private theorem invisible {A : Type} (xs ys : List A) (p : A → Bool)
    (none : ∀ y ∈ ys, p y = false) :
    (xs ++ ys).filter p = xs.filter p := by
  have empty : ys.filter p = [] := by
    induction ys with
    | nil => rfl
    | cons a as ih =>
      simp [List.filter,none a (.head _),ih (fun y m => none y (.tail _ m))]
  induction xs with
  | nil => exact empty
  | cons a as ih => simp [List.filter,ih]

theorem material_unchanged (k : Case P) (seen : Moment)
    (d : List (DebtorFinding String P)) (f : List (Knowledge String P))
    (late : ∀ a ∈ d, seen.before a.knownOn = true)
    (later : ∀ a ∈ f, seen.before a.provedOn = true) :
    material (add k d f) seen = material k seen := by
  simp only [material,add]
  rw [invisible _ d _ (fun y m => by simp [late y m]),
      invisible _ f _ (fun y m => by simp [later y m])]

theorem noHindsight (k : Case P) (seen : Moment)
    (d : List (DebtorFinding String P)) (f : List (Knowledge String P))
    (late : ∀ a ∈ d, seen.before a.knownOn = true)
    (later : ∀ a ∈ f, seen.before a.provedOn = true) :
    record (add k d f) seen = record k seen := by
  have same := material_unchanged k seen d f late later
  unfold record
  rw [same]
  rfl

def consistent (k : Case P) (seen : Moment) (v : EntryAt P) :=
  let a := material k seen
  v.balance = position a.contest k.row.time seen ∧
  v.allocation = risk a.contest a.row k.row.time seen ∧
  (∀ o, v.combined = .ok o ↔ outcome a seen o) ∧
  (∀ e, v.combined = .error e ↔ replay a seen = .error e)

theorem canonical (k : Case P) (seen : Moment) (v : EntryAt P) :
    consistent k seen v ↔ v = record k seen := by
  constructor
  · rintro ⟨balance,allocation,yes,no⟩
    have eq : v.combined = read (material k seen) seen := by
      cases g : v.combined with
      | ok o => exact ((read_iff ..).mpr ((yes o).mp g)).symm
      | error e => exact ((error_iff ..).mpr ((no e).mp g)).symm
    cases v
    simp only [record,EntryAt.mk.injEq]
    exact ⟨balance,allocation,eq⟩
  rintro rfl
  exact ⟨rfl,rfl,read_iff _ _,error_iff _ _⟩

theorem allDates (k : Case P) :
    ∃ diary : Moment → EntryAt P, (∀ t, consistent k t (diary t)) ∧
      ∀ other, (∀ t, consistent k t (other t)) → other = diary := by
  exact ⟨record k,fun t => (canonical ..).mpr rfl,
    fun other ok => funext (fun t => (canonical ..).mp (ok t))⟩

end Obligations.Audit.TransferArchive
