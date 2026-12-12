import Obligations.TransferredDefences

namespace Obligations.Audit.ArrivalLoop
open ClaimTransfer ClaimTransfer.Defences
open Surety (Moment)
variable {K P I : Type}

abbrev Log (K P : Type) := List (Arrival K P)
abbrev Step (K P : Type) := Except Problem (ForInStep (Log K P))

def clear (g : Moment) (xs : Log K P) :=
  ∀ a ∈ xs, a.time.before g = false

def Same (g : Moment) (xs ys : Log K P) :=
  (clear g xs ↔ clear g ys) ∧ (clear g (xs.filter Arrival.certain) ↔ clear g (ys.filter Arrival.certain))

variable (g : Moment)

theorem prepend {xs ys : Log K P} (same : Same g xs ys)
    (p : Proposal K P) (i : Nat) (t u : Moment) (b c : Bool) (eq : t.before g = u.before g) :
    Same g (⟨p,i,t,b,c⟩ :: xs) (⟨p,i,u,b,c⟩ :: ys) := by
  cases b <;> simp [Same,clear,List.filter,eq] at same ⊢ <;> simp [same.1,same.2]

inductive Paired : Except Problem (Log K P) → Except Problem (Log K P) → Prop where
  | fail (e) : Paired (.error e) (.error e)
  | ok {x y} : Same g x y → Paired (.ok x) (.ok y)

inductive Good : Step K P → Step K P → Prop where
  | fail (e) : Good (.error e) (.error e)
  | ok {x y} : Same g x y → Good (.ok (.yield x)) (.ok (.yield y))

theorem loop {A : Type} (f h : A → Log K P → Step K P) (xs : List A)
    (valid : ∀ a ∈ xs, ∀ u v, Same g u v → Good g (f a u) (h a v))
    (u v : Log K P) (s : Same g u v) :
    Paired g (List.forIn.loop f xs u) (List.forIn.loop h xs v) := by
  induction xs generalizing u v with
  | nil => exact .ok s
  | cons a xs ih =>
    have step := valid a (.head _) u v s
    rw [List.forIn.loop,List.forIn.loop]
    cases left : f a u <;> cases right : h a v <;>
      rw [left,right] at step <;> cases step
    · exact .fail _
    · exact ih (fun b hb => valid b (.tail _ hb)) _ _ (by assumption)

variable [DecidableEq K] [DecidableEq P]
def later (a b : Moment) := if a.before b then b else a

def read (p : Proposal K P) (i : Nat) (cut : Moment) (n : Notice K P) (seen : Log K P) :
    Except Problem (ForInStep (Log K P)) := do
  let st ← (n.state p cut).mapError Problem.transfer
  if st = .absent then return .yield seen
  match n.delivery with
  | .received t | .deemed t => return .yield (⟨p,i,later t p.move.effective,true,true⟩ :: seen)
  | .unproved =>
    let earliest := later n.sent p.move.effective
    let possible ← ({n with delivery := .received earliest} : Notice K P).state p cut |>.mapError Problem.transfer
    if possible != .absent then return .yield (⟨p,i,earliest,false,true⟩ :: seen)
    return .yield seen
  | .notDelivered => return .yield seen

def learn (p : Proposal K P) (i : Nat) (a : Awareness K P) (n : Notice K P) (seen : Log K P) :
    Except Problem (ForInStep (Log K P)) := do
  match n.delivery with
  | .received t | .deemed t =>
    if (t.before p.move.effective || !n.reportsCompletedTransfer) && !a.learnedOfCompletion.before t then
      let st ← ({n with clearFutureDate := true} : Notice K P).state p a.learnedOfCompletion
        |>.mapError Problem.transfer
      if st != .absent then return .yield (⟨p,i,a.learnedOfCompletion,true,false⟩ :: seen)
    return .yield seen
  | _ => return .yield seen

def check (p : Proposal K P) (i : Nat) (cut : Moment) (ns : List (Notice K P))
    (a : Awareness K P) (seen : Log K P) : Except Problem (ForInStep (Log K P)) := do
  if a.right = p.move.right && a.deal = p.id && a.debtor = p.move.debtor &&
      !cut.before a.learnedOfCompletion then
    if a.learnedOfCompletion.before p.move.effective then throw .chronology
    return .yield (← List.forIn.loop (learn p i a) ns seen)
  return .yield seen

def stage (ns : List (Notice K P)) (file : Record K P) (cut : Moment)
    (s : Nat × Stage K P) (seen : Log K P) : Except Problem (ForInStep (Log K P)) := do
  let (i,st) := s
  let xs ← List.forIn.loop (read st.proposal i cut) ns seen
  return .yield (← List.forIn.loop (check st.proposal i cut ns) file.awareness xs)

theorem run (chain : Series K P I) (suffix : List (Stage K P)) (file : Record K P) (cut : Moment) :
    arrivals chain suffix file cut = (do
      let xs ← List.forIn.loop (stage chain.base.notices file cut) suffix.enum []
      return xs) := by rfl

end Obligations.Audit.ArrivalLoop
