import Audit.LedgerGrid
import Audit.PostingStages

namespace Obligations.Audit.TraceGrid
open ClaimTransfer NoticeScenarios NoticeGrid PostingGrid LedgerGrid
open Surety (Moment)
variable {K P I : Type} [DecidableEq K] [DecidableEq P] [DecidableEq I]
variable (ts : List Moment) (c : Series K P I)

theorem kept (row : Row K P I) (cur : Cursor c) (ok : Good ts c cur)
    (out : ForInStep (Cursor c)) (run : process c row cur = .ok out) :
    ∃ next, out = .yield next ∧ Good ts c next := by
  have both := span ts ok.1 (fun x => !row.time.before x.proposal.move.effective)
  unfold process at run
  generalize cur.fst.span _ = pair at run both
  obtain ⟨before,after⟩ := pair
  cases h : List.forIn.loop (move c) before cur.snd with
  | error _ => simp [h,bind,Except.bind] at run
  | ok next =>
    have active := moved ts c before both.1 cur.snd next ok.2 h
    cases e : c.post next row with
    | error _ => simp [h,e,bind,Except.bind] at run
    | ok last =>
      have stages := posted c next last row e
      simp only [h,e,bind,Except.bind,pure,Except.pure,Except.ok.injEq] at run
      have valid : Covered ts last := by
        unfold Covered; rw [stages]; exact active
      exact ⟨_,run.symm,both.2,valid⟩

theorem congr_loop {A B : Type} (f h : A → B → Except Issue (ForInStep B))
    (ok : B → Prop) (ls : List A) (cur : B) (initial : ok cur)
    (step : ∀ a ∈ ls, ∀ b, ok b → f a b = h a b)
    (keep : ∀ a b, ok b → ∀ v, h a b = .ok v → ∃ n, v = .yield n ∧ ok n) :
    List.forIn.loop f ls cur = List.forIn.loop h ls cur ∧
    ∀ last, List.forIn.loop h ls cur = .ok last → ok last := by
  induction ls generalizing cur with
  | nil =>
    refine ⟨rfl,?_⟩
    intro last e
    simp [List.forIn.loop,pure,Except.pure] at e
    exact e ▸ initial
  | cons a rest ih =>
    rw [List.forIn.loop,List.forIn.loop,step a (.head _) cur initial]
    cases e : h a cur with
    | error _ => exact ⟨rfl,fun _ bad => by contradiction⟩
    | ok z =>
      obtain ⟨next,rfl,good⟩ := keep a cur initial z e
      exact ih next good (fun x m => step x (.tail _ m))

theorem rows {xs ys : List (Notice K P)} (r : Related ts xs ys)
    (first : c.base.proposal.move.effective ∈ ts) (ls : List (Row K P I))
    (times : ∀ row ∈ ls, row.time ∈ ts) (cur : Cursor c) (ok : Good ts c cur) :
    List.forIn.loop (process (replaceLetters c xs)) ls cur =
      List.forIn.loop (process (replaceLetters c ys)) ls cur ∧
    ∀ last, List.forIn.loop (process (replaceLetters c ys)) ls cur = .ok last → Good ts c last := by
  exact congr_loop _ _ (Good ts c) ls cur ok
    (fun row mem => single ts c r row (times row mem) first) (kept ts (replaceLetters c ys))

def stamps (cut : Moment) : List Moment :=
  c.base.proposal.move.effective ::
    (((c.movesThrough cut).toOption.getD []).map fun x => x.proposal.move.effective) ++
    (((c.base.paymentRows cut).toOption.getD []).map fun x => x.time)

def computeWith (ns : List (Notice K P)) (cut : Moment) : Except Issue (State c) := do
  let moves ← c.movesThrough cut
  let ls ← c.base.paymentRows cut
  let start : State c := {account := Account.opening c.base.claim}
  let cursor ← List.forIn.loop (process (replaceLetters c ns)) ls ⟨moves,start⟩
  let result ← List.forIn.loop (move c) cursor.fst cursor.snd
  return result

theorem with_eq (ns : List (Notice K P)) (cut : Moment) :
    (replaceLetters c ns).atTime cut = computeWith c ns cut := by
  rw [eq_compute]
  rfl

theorem account {xs ys : List (Notice K P)} (r : Related ts xs ys) (cut : Moment)
    (all : ∀ t ∈ stamps c cut, t ∈ ts) :
    (replaceLetters c xs).atTime cut = (replaceLetters c ys).atTime cut ∧
      ∀ last, (replaceLetters c ys).atTime cut = .ok last → Covered ts last := by
  rw [with_eq,with_eq]
  simp only [computeWith,bind,Except.bind,pure,Except.pure]
  cases a : c.movesThrough cut with
  | error _ => exact ⟨rfl,fun _ e => by contradiction⟩
  | ok ps =>
    cases b : c.base.paymentRows cut with
    | error _ => exact ⟨rfl,fun _ e => by contradiction⟩
    | ok ls =>
      simp only [stamps,a,b,Except.toOption,Option.getD,List.cons_append] at all
      have moves : Within ts ps := fun p hp => all _ (.tail _
        ((ChoiceLossBook.mem_append ..).mpr (.inl (List.mem_map.mpr ⟨p,hp,rfl⟩))))
      have times : ∀ row ∈ ls, row.time ∈ ts := fun row m => all _ (.tail _
        ((ChoiceLossBook.mem_append ..).mpr (.inr (List.mem_map.mpr ⟨row,m,rfl⟩))))
      let start : State c := {account := Account.opening c.base.claim}
      let cur : Cursor c := ⟨ps,start⟩
      obtain ⟨eq,good⟩ := rows ts c r (all _ (.head _)) ls times cur
        ⟨moves,by simp [Covered,cur,start]⟩
      dsimp only
      dsimp only [cur,start] at eq
      rw [eq]
      refine ⟨rfl,?_⟩
      cases h : List.forIn.loop (process (replaceLetters c ys)) ls cur with
      | error _ =>
        intro _ e; contradiction
      | ok next =>
        obtain ⟨within,prior⟩ := good next h
        dsimp only
        cases e : List.forIn.loop (move c) next.fst next.snd with
        | error _ => simp [e]
        | ok last =>
          have done := moved ts c _ within _ last prior e
          simpa [e] using done

end Obligations.Audit.TraceGrid
