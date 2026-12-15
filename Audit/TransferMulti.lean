import Audit.TransferContinuationProof

namespace Obligations.Audit.TransferMulti
open ClaimTransfer Priority TransferPriority TransferRun TransferReplay TransferDelta
open TransferArchive (material record)
open TransferContinuation (Plan Result)
open Surety (Moment)
variable {P : Type} [DecidableEq P]

/-- Срез после последней проводки до следующего распоряжения.
Платёж с отметкой самой уступки остаётся в следующем журнале. -/
def inside (k : Case P) (stop : Moment) (p : Plan P) (v : Wire P) :=
  decide (v.right = k.contest.bundle.link.origin.target.duty) && !stop.before v.time &&
    v.time.before p.proposal.move.effective

def latest (k : Case P) (stop : Moment) (p : Plan P) : List (Wire P) → Moment
  | [] => k.row.time
  | v::vs =>
    let t := latest k stop p vs
    if inside k stop p v && t.before v.time then v.time else t

def cutoff (k : Case P) (stop : Moment) (p : Plan P) :=
  latest k stop p k.contest.original

variable (k : Case P) (stop seen : Moment) (p : Plan P)

theorem bounds (date : stop.before k.row.time = false)
    (start : k.row.time.before p.proposal.move.effective = true) (vs : List (Wire P)) :
    (latest k stop p vs).before k.row.time = false ∧
    stop.before (latest k stop p vs) = false ∧
    (latest k stop p vs).before p.proposal.move.effective = true ∧
    ∀ v ∈ vs, inside k stop p v = true → (latest k stop p vs).before v.time = false := by
  induction vs with
  | nil => simp [latest,date,start,Moment.before] at * <;> omega
  | cons v vs ih =>
    obtain ⟨lo,hi,lt,all⟩ := ih
    rw [latest]
    dsimp only
    split
    · rename_i h
      have ⟨yes,after⟩ := Bool.and_eq_true _ _ |>.mp h
      simp [inside] at yes
      refine ⟨?_,yes.1.2,yes.2,?_⟩
      · simp [Moment.before] at lo after ⊢; omega
      intro w m ok
      rcases List.mem_cons.mp m with rfl|e
      · simp [Moment.before]
      have prev := all w e ok
      simp [Moment.before] at after prev ⊢; omega
    rename_i h
    refine ⟨lo,hi,lt,?_⟩
    intro w m ok
    rcases List.mem_cons.mp m with rfl|e
    · simpa [ok] using h
    exact all w e ok

def file (v : Wire P) := {k with row := v}

def named (v : Wire P) :=
  (material k seen).contest.evidence.any fun f =>
    decide (f.right = v.right ∧ f.receipt = v.id)

def check (v : Wire P) : Bool :=
  let e := record (file k v) seen
  match e.allocation with
  | .ok none => !named k seen v
  | _ => e.combined.toOption.isSome

def clear (v : Wire P) :=
  ((record (file k v) seen).allocation = .ok none ∧ named k seen v = false) ∨
    ∃ o, (record (file k v) seen).combined = .ok o ∧
      (record (file k v) seen).allocation ≠ .ok none

theorem check_iff (v : Wire P) : check k seen v = true ↔ clear k seen v := by
  unfold check clear
  dsimp only
  cases h : (record (file k v) seen).allocation with
  | error e => cases (record (file k v) seen).combined <;> simp [Except.toOption]
  | ok x => cases x <;> cases (record (file k v) seen).combined <;> simp [Except.toOption]

inductive Failure where
  | dates
  | book (e : TransferRun.Gap)
  | unmatched (id : String)
  | next (e : TransferContinuation.Failure)
  deriving DecidableEq

def wires (b : Book P) := k.row :: b.lines.map Line.wire

def evaluate : Except Failure (Book P × Result P) :=
  let cut := cutoff k stop p
  if stop.before k.row.time || !k.row.time.before p.proposal.move.effective then .error .dates else
  match archive k cut seen with
  | .error e => .error (.book e)
  | .ok b =>
    match (wires k b).find? (fun v => !check k seen v) with
    | some v => .error (.unmatched v.id)
    | none =>
      match TransferContinuation.inspect k cut stop seen p with
      | .error e => .error (.next e)
      | .ok r => .ok (b,r)

end Obligations.Audit.TransferMulti
