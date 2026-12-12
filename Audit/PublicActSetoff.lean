import Audit.PublicActRegister
import Audit.SetoffPostingConsistency

namespace Obligations.Audit.PublicActSetoff
open Discharge Consistency
open Surety (Moment)

/-- Один момент доступности сведений. Книга правовых последствий запретов
служит исходной книгой для зачёта однородных встречных требований. -/
def settle [DecidableEq P] (base : Book String P) (acts : List (PublicAct.Ban P))
    (notices : List (Setoff.Notice P)) (seen : Moment) := do
  let projected ← PublicAct.project base acts seen seen
  let posted ← Setoff.evaluate projected.legal notices seen
  return (projected,posted)

theorem settle_exact [DecidableEq P] (base : Book String P) (acts : List (PublicAct.Ban P))
    (ns : List (Setoff.Notice P)) (seen : Moment) :
    settle base acts ns seen = .ok (books,posted) ↔
      PublicAct.project base acts seen seen = .ok books ∧ Setoff.evaluate books.legal ns seen = .ok posted := by
  cases a : PublicAct.project base acts seen seen with
  | error err => simp [settle,a,bind,Except.bind]
  | ok r =>
    cases b : Setoff.evaluate r.legal ns seen <;>
      simp [settle,a,b,bind,Except.bind,pure,Except.pure] <;> rintro rfl <;> simp [b]

theorem joint_result [DecidableEq P] (base : Book String P) (acts : List (PublicAct.Ban P))
    (ns : List (Setoff.Notice P)) (seen : Moment) (run : settle base acts ns seen = .ok (books,posted)) :
    PublicActRegister.Matches base seen seen (acts.filter (fun a => !seen.before a.issued)).eraseDups books.assessments ∧
    Composition.Witness (SetoffPostingConsistency.model P) ⟨(books.legal,ns),seen,seen,()⟩ posted ∧
    ∀ k (d : Duty String P) (history : Delay.Case String P) cut,
      (books.legal.throughDate seen).findDuty k = .ok d →
      posted.book.history k cut seen = .ok history →
      history.interruptions = d.case.interruptions := by
  obtain ⟨projection,post⟩ := (settle_exact ..).mp run
  refine ⟨(PublicActRegister.project_register _ _ _ _ projection).1,
    SetoffPostingConsistency.posting_witness _ post,?_⟩
  intro k d history cut duty read
  have frame := (SetoffPostingConsistency.posted_history_preserves_facts _ _ _ _ _ _ _ _ _ post duty read).2
  have preserved := congrArg (fun c : Delay.Case String P => c.interruptions) frame
  exact preserved

/-- Чтение на дату внутри той же истории проводок. После снятия запрета
уже зачтённые части отсекаются по обеим сторонам заявления. -/
def openAfter [DecidableEq P] (posted : Setoff.Result P) (key : Target String P)
    (extent : Extent) (cut seen : Moment) := do
  let d ← posted.book.findDuty key
  let h ← posted.book.history key cut seen
  h.openParts (← d.range extent) cut seen

theorem posted_parts_closed [DecidableEq P] (base : Book String P) (acts : List (PublicAct.Ban P))
    (ns : List (Setoff.Notice P)) (date : Moment) (run : settle base acts ns date = .ok (books,posted))
    (m : Setoff.Match) (mem : m ∈ posted.entries) :
    ∃ (active passive : Target String P) (id : String) (known : Moment), m.passiveRef = (passive.contract,passive.duty) ∧
      (⟨active,id,m.effective,.part m.activePart,.decided true known,.setoff m.declaration⟩ : Record String P) ∈ posted.book.records ∧
      (⟨passive,id,m.effective,.part m.passivePart,.decided true known,.setoff m.declaration⟩ : Record String P) ∈ posted.book.records ∧
      ∀ (side : Bool) (cut seen : Moment) (extent : Extent) (parts : List Subsidiary.Portion) (u : Nat),
        cut.before m.effective = false → seen.before known = false →
        openAfter posted (if side then active else passive) extent cut seen = .ok parts →
        (if side then m.activePart else m.passivePart).has u = true →
        parts.any (·.has u) = false := by
  obtain ⟨_,post⟩ := (settle_exact ..).mp run
  obtain ⟨a,p,id,known,key,left,right,closed⟩ := SetoffPostingConsistency.matched_units_excluded _ _ _ _ post m mem
  refine ⟨a,p,id,known,key,left,right,?_⟩
  intro side cut seen extent parts u reached available read inside
  let target := if side then a else p
  change openAfter posted target extent cut seen = .ok parts at read
  cases duty : posted.book.findDuty target with
  | error err => simp [openAfter,duty,bind,Except.bind] at read
  | ok d =>
    cases history : posted.book.history target cut seen with
    | error err => simp [openAfter,duty,history,bind,Except.bind] at read
    | ok h =>
      cases range : d.range extent with
      | error err => simp [openAfter,duty,history,range,bind,Except.bind] at read
      | ok scope =>
        simp [openAfter,duty,history,range,bind,Except.bind] at read
        have zero := closed side cut seen d h scope parts u reached available duty history read inside
        cases has : parts.any (·.has u) with
        | false => rfl
        | true =>
          obtain ⟨q,member,hit⟩ := List.any_eq_true.mp has
          have selected : q ∈ parts.filter (·.has u) := List.mem_filter.mpr (And.intro member hit)
          cases eq : parts.filter (·.has u) with
          | nil => rw [eq] at selected; contradiction
          | cons x xs => simp [eq] at zero

/-- Если следующий проход зачёта использует остаток из той же книги, то
единица, отсутствующая в этом остатке, не получает новой проводки. -/
theorem next_stage_count {S E : Type} (entries : S → List Setoff.Match)
    (write : (s : S) → (c : Setoff.Chunk) → Except E {t : S // c.Records (entries s) (entries t)})
    (missing : E) (fuel left : Nat) (xs ys : List Subsidiary.Portion) (s last : S)
    (packed : Setoff.packJournal entries write missing fuel left xs ys s = .ok last)
    (side : Bool) (unit : Nat) (closed : (if side then xs else ys).any (·.has unit) = false) :
    Setoff.Match.unitCount (entries last) side unit = Setoff.Match.unitCount (entries s) side unit := by
  obtain ⟨lo,hi⟩ := Setoff.packJournal_bounds entries write missing fuel left xs ys s last packed side unit
  let parts := if side then xs else ys
  have empty : (parts.filter (·.has unit)) = [] := by
    cases eq : parts.filter (·.has unit) with
    | nil => rfl
    | cons q qs =>
      have mem : q ∈ parts.filter (·.has unit) := eq ▸ List.Mem.head _
      have openUnit : parts.any (·.has unit) = true := List.any_eq_true.mpr ⟨q,List.mem_filter.mp mem⟩
      change parts.any (·.has unit) = false at closed
      rw [closed] at openUnit
      contradiction
  change _ ≤ _ + (parts.filter (·.has unit)).length at hi
  rw [empty] at hi
  exact Nat.le_antisymm (by simpa using hi) lo

end Obligations.Audit.PublicActSetoff
