import Audit.TransferRunPath

namespace Obligations.Audit.TransferRun
open ClaimTransfer Priority TransferPriority TransferDelta TransferReplay
open Surety (Moment)
variable {P : Type} [DecidableEq P]

structure Book (P : Type) where
  title : Title P
  start : Balance
  lines : List (Line P)
  deriving DecidableEq

def Book.last (b : Book P) := finish b.start b.lines

def suffix (w : Wire P) (ws : List (Wire P)) :=
  ws.filter (fun v => w.time.before v.time)

def build (c : Contest P) (w : Wire P) (stop seen : Moment) (ws : List (Wire P))
    (g : Title P) (a : Balance) : Except Gap (Book P) :=
  match walk c seen g w.time a (suffix w ws) with
  | .error e => .error e
  | .ok ls =>
    match point c seen g stop with
    | none => .error ⟨stop,none,explain c stop seen⟩
    | some z => if z = finish a ls then .ok ⟨g,a,ls⟩ else .error ⟨stop,none,.ending⟩

theorem build_iff (c : Contest P) (w : Wire P) (stop seen : Moment) (ws : List (Wire P))
    (g : Title P) (a : Balance) (b : Book P) :
    build c w stop seen ws g a = .ok b ↔
      b.title = g ∧ b.start = a ∧ path c seen g w.time a (suffix w ws) b.lines ∧
        observed c seen g stop b.last := by
  constructor
  · intro h
    unfold build at h
    split at h
    · contradiction
    rename_i ls e
    split at h
    · contradiction
    rename_i z last
    split at h
    · rename_i eq
      subst z
      cases h
      exact ⟨rfl,rfl,(walk_iff ..).mp e,(point_iff ..).mp last⟩
    contradiction
  cases b with
  | mk title start ls =>
    rintro ⟨rfl,rfl,p,ok⟩
    simp [build,(walk_iff ..).mpr p,(point_iff ..).mpr ok,Book.last] at *

def clean (c : Contest P) (stop : Moment) : Bool :=
  c.original.all fun v =>
    decide (v.right ≠ c.bundle.link.origin.target.duty) || stop.before v.time ||
    v.time.before c.bundle.link.origin.arose || authentic v v

def eligible (c : Contest P) (w : Wire P) (stop seen : Moment) :=
  !seen.before stop && !stop.before w.time &&
    decide (Formation.assess c.bundle.link.origin w.time seen = some true) && clean c stop

def run (c : Contest P) (w : Wire P) (stop seen : Moment) : Except Gap (Book P) :=
  if !eligible c w stop seen then .error ⟨w.time,some w.id,
      if seen.before stop || stop.before w.time then .chronology else if !clean c stop then .prejudged else .origin⟩ else
  match raw c stop with
  | .error err => .error ⟨stop,none,.original err⟩
  | .ok ws =>
    if ws.find? (fun row => row.id == w.id) != some w then .error ⟨w.time,some w.id,.absent⟩ else
    match (race c).atTime w.time seen with
    | .error e => .error ⟨w.time,some w.id,.account e⟩
    | .ok order =>
      match order.first with
      | none => .error ⟨w.time,some w.id,.noHolder⟩
      | some g =>
        match point c seen g w.time with
        | none => .error ⟨w.time,some w.id,explain c w.time seen⟩
        | some a => build c w stop seen ws g a

def follows (c : Contest P) (w : Wire P) (stop seen : Moment) (b : Book P) :=
  seen.before stop = false ∧ stop.before w.time = false ∧
  (Formation.established c.bundle.link.origin w.time seen ∧ clean c stop = true) ∧
  ∃ ws, raw c stop = .ok ws ∧ ws.find? (fun row => row.id == w.id) = some w ∧
    observed c seen b.title w.time b.start ∧
    path c seen b.title w.time b.start (suffix w ws) b.lines ∧ observed c seen b.title stop b.last

theorem run_iff (c : Contest P) (w : Wire P) (stop seen : Moment) (b : Book P) :
    run c w stop seen = .ok b ↔ follows c w stop seen b := by
  have allowed : eligible c w stop seen = true ↔ seen.before stop = false ∧
      stop.before w.time = false ∧ (Formation.established c.bundle.link.origin w.time seen ∧ clean c stop = true) := by
    simp [eligible,Formation.exact,and_assoc]
  constructor
  · intro h
    unfold run at h
    split at h <;> try contradiction
    rename_i yes
    obtain ⟨clock,time,proof⟩ := allowed.mp (by simpa using yes)
    split at h <;> try contradiction
    rename_i ws rows
    split at h <;> try contradiction
    rename_i hit
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> try contradiction
    rename_i start
    obtain ⟨g,a,trail,last⟩ := (build_iff ..).mp h
    refine ⟨clock,time,proof,ws,rows,by simpa using hit,?_⟩
    rw [g,a]
    exact ⟨(point_iff ..).mp start,trail,last⟩
  rintro ⟨clock,time,proof,ws,rows,hit,initial,trail,last⟩
  have start := (point_iff ..).mpr initial
  obtain ⟨later,_,order,_⟩ := initial
  simp only [run,allowed.mpr ⟨clock,time,proof⟩,rows,hit,order,start,
    Bool.not_true,Bool.false_eq_true,if_false,bne_self_eq_false]
  exact (build_iff ..).mpr ⟨rfl,rfl,trail,last⟩

def archive (k : Case P) (stop seen : Moment) :=
  run (TransferArchive.material k seen).contest k.row stop seen

theorem unique (c : Contest P) (w : Wire P) (stop seen : Moment) (b d : Book P)
    (x : follows c w stop seen b) (y : follows c w stop seen d) : b = d :=
  Except.ok.inj (((run_iff ..).mpr x).symm.trans ((run_iff ..).mpr y))

end Obligations.Audit.TransferRun
