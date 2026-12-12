import Audit.PostingGrid

namespace Obligations.Audit.LedgerGrid
open ClaimTransfer NoticeScenarios NoticeGrid PostingGrid
open Surety (Moment)
variable {K P I : Type} [DecidableEq K] [DecidableEq P] [DecidableEq I]
variable (ts : List Moment) (c : Series K P I)

abbrev State (c : Series K P I) := ChainState K P c.base.claim.quantity
abbrev Cursor (c : Series K P I) := MProd (List (NextTransfer K P)) (State c)
abbrev Row (K P I : Type) := Entry K (Posting K P I)

def move (p : NextTransfer K P) (s : State c) :
    Except Issue (ForInStep (State c)) := do
  return .yield (← c.applyMove s p)

def process (row : Row K P I) (cur : Cursor c) :
    Except Issue (ForInStep (Cursor c)) := do
  let (before,after) := cur.fst.span (fun x => !row.time.before x.proposal.move.effective)
  let s ← List.forIn.loop (move c) before cur.snd
  let next ← c.post s row
  return .yield ⟨after,next⟩

def compute (cut : Moment) : Except Issue (State c) := do
  let moves ← c.movesThrough cut
  let rows ← c.base.paymentRows cut
  let start : State c := {account := Account.opening c.base.claim}
  let cursor ← List.forIn.loop (process c) rows ⟨moves,start⟩
  let result ← List.forIn.loop (move c) cursor.fst cursor.snd
  return result

theorem eq_compute (cut : Moment) : c.atTime cut = compute c cut := by rfl

def Within (ps : List (NextTransfer K P)) :=
  ∀ p ∈ ps, p.proposal.move.effective ∈ ts

theorem span {ps : List (NextTransfer K P)} (ok : Within ts ps) (p : NextTransfer K P → Bool) :
    Within ts (ps.span p).1 ∧ Within ts (ps.span p).2 := by
  have aux (xs acc : List (NextTransfer K P)) (h : Within ts xs) (a : Within ts acc.reverse) :
      Within ts (List.span.loop p xs acc).1 ∧ Within ts (List.span.loop p xs acc).2 := by
    induction xs generalizing acc with
    | nil => exact ⟨a,h⟩
    | cons x xs ih =>
      rw [List.span.loop]
      cases p x with
      | false => exact ⟨a,h⟩
      | true =>
        refine ih _ (fun y hy => h y (.tail _ hy)) ?_
        rw [List.reverse_cons]
        intro y hy
        rcases (ChoiceLossBook.mem_append ..).mp hy with mem|mem
        · exact a y mem
        · simp at mem; subst y; exact h x (.head _)
  exact aux ps [] ok (by simp [Within])

theorem moved (ps : List (NextTransfer K P)) (ok : Within ts ps) (s state : State c)
    (prior : Covered ts s) (h : List.forIn.loop (move c) ps s = .ok state) :
    Covered ts state := by
  induction ps generalizing s with
  | nil =>
    simp [List.forIn.loop,pure,Except.pure] at h
    exact h ▸ prior
  | cons p ps ih =>
    cases e : c.applyMove s p with
    | error _ => simp [List.forIn.loop,move,e,bind,Except.bind] at h
    | ok next =>
      rw [List.forIn.loop] at h
      simp only [move,e,bind,Except.bind,pure,Except.pure] at h
      exact ih (fun x hx => ok x (.tail _ hx)) next
        (appended ts c s next p prior (ok p (.head _)) e) h

def Good (cur : Cursor c) := Within ts cur.fst ∧ Covered ts cur.snd

variable {xs ys : List (Notice K P)}

theorem move_free (ns : List (Notice K P)) :
    move (replaceLetters c ns) = move c := by rfl

def update (ns : List (Notice K P)) (row : Row K P I) (cur : Cursor c)
    (pair : List (NextTransfer K P) × List (NextTransfer K P)) :
    Except Issue (ForInStep (Cursor c)) := do
  let next ← List.forIn.loop (move c) pair.1 cur.snd
  let last ← (replaceLetters c ns).post next row
  return .yield ⟨pair.2,last⟩

theorem updated (r : Related ts xs ys) (row : Row K P I) (time : row.time ∈ ts)
    (first : c.base.proposal.move.effective ∈ ts)
    (cur : Cursor c) (ok : Good ts c cur)
    (pair : List (NextTransfer K P) × List (NextTransfer K P))
    (before : Within ts pair.1) :
    update c xs row cur pair = update c ys row cur pair := by
  unfold update
  cases h : List.forIn.loop (move c) pair.1 cur.snd with
  | error _ => rfl
  | ok next =>
    have active := moved ts c _ before cur.snd next ok.2 h
    have eq := post_eq ts r c next row time first active
    exact congrArg (fun e : Except Issue (State c) =>
      e.bind (fun last => Except.ok (ForInStep.yield (MProd.mk pair.2 last)))) eq

theorem single (r : Related ts xs ys) (row : Row K P I) (time : row.time ∈ ts)
    (first : c.base.proposal.move.effective ∈ ts)
    (cur : Cursor c) (ok : Good ts c cur) :
    process (replaceLetters c xs) row cur = process (replaceLetters c ys) row cur := by
  have both := span ts ok.1 (fun x => !row.time.before x.proposal.move.effective)
  have eq := updated ts c r row time first cur ok _ both.1
  unfold process
  cases h : cur.fst.span (fun x => !row.time.before x.proposal.move.effective) with
  | mk before after =>
    rw [h] at eq
    exact eq
end Obligations.Audit.LedgerGrid
