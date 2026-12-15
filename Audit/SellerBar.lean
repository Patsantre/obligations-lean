import Audit.AssignedBar
import Audit.SellerSetoff
import Audit.SetoffAmountConsistency

namespace Obligations.Audit.SellerBar
open SellerSetoff
open Consistency Composition RecipientPayment PaymentAllocation FundedSeries SellerDays
open EpisodeSource Damages SellerEpisode SellerSearch
open ClaimTransfer.Bargain (Attribution)
open MeasuredSearch (Query)
variable {D P I Q R : Type} {s : Sales String P I} {t : Tender s}
variable [DecidableEq D] [DecidableEq P]
variable (h : ThirdPartyClaims.History t Q R) (r : Register D String P)
variable (ev : List (Attribution String P)) (xs : FundedApplications.Input String P)
variable (d : Source String P) (duty ruble : String) (q : Query) (n : Nat)

variable (a : Request P) (reading : AssignedSetoff.Reading)
variable (u : Summary) (o : AssignedSetoff.Result P)

theorem registered :
    Paragraphs.Specializes (SetoffAmountConsistency.barredModel P)
      (Paragraphs.entry ⟨.termination,4⟩).statement ∧
    Paragraphs.Specializes (SetoffAmountConsistency.model P)
      (Paragraphs.entry ⟨.termination,5⟩).statement :=
  ⟨.typeArg P (.arg inferInstance .direct),.typeArg P .direct⟩

def expired := a.notice.active.limitationExpired.atTime r.through = some true
instance : Decidable (expired r a) := by unfold expired; infer_instance

/-- Отдельная сверка двух параграфов. Любое расхождение отклоняется. -/
noncomputable def check (mode := AssignedSetoff.Reading.sarbash2016) := do
  let (before,after) ← run h r ev xs d duty ruble q n a mode
  if expired r a ∧ after.ledger.entries ≠ [] then none else some (before,after)

def Compatible := expired r a → ∀ b : Discharge.Book String P,
  Witness (SetoffAmountConsistency.barredModel P) ⟨(b,a.notice),r.through,r.through,()⟩
    o.ledger.entries

theorem compatible : Compatible r a o ↔ (expired r a → o.ledger.entries = []) := by
  constructor
  · intro cert ban
    exact (cert ban a.other).1
  · intro eq ban b
    obtain ⟨rows,w⟩ := SetoffAmountConsistency.barred_realizable
      (⟨(b,a.notice),r.through,r.through,()⟩ : Assessment _ Unit) ban
    have empty : rows = [] := w.1
    rw [eq ban,← empty]
    exact w

theorem exact :
    check h r ev xs d duty ruble q n a reading = some (u,o) ↔
      (∃ v, Joined h r ev xs d duty ruble q n a reading u o v) ∧ Compatible r a o := by
  rw [← common,compatible]
  unfold check
  cases run h r ev xs d duty ruble q n a reading with
  | none => simp
  | some pair =>
    obtain ⟨x,y⟩ := pair
    change (if expired r a ∧ y.ledger.entries ≠ [] then none else some (x,y)) = _ ↔ _
    by_cases c : expired r a ∧ y.ledger.entries ≠ []
    · rw [if_pos c]
      constructor
      · intro e; cases e
      · rintro ⟨eq,ok⟩
        cases eq
        exact False.elim (c.2 (ok c.1))
    · rw [if_neg c]
      constructor
      · intro e
        cases e
        exact ⟨rfl,fun ban => Classical.byContradiction (fun ne => c ⟨ban,ne⟩)⟩
      · exact And.left

theorem preserved (valid : check h r ev xs d duty ruble q n a reading = some (u,o))
    (ban : expired r a) : o.holderRemaining = u.successor := by
  obtain ⟨⟨_,_,_,_,_,share,w⟩,cert⟩ := (exact ..).mp valid
  have empty := (compatible ..).mp cert ban
  have sum : o.ledger.applied a.notice.id + o.holderRemaining = o.holderBefore := w.1.2.1
  simpa [Setoff.Result.applied,empty,share] using sum

def facts : AssignedBar.Input P Unit :=
  ⟨⟨price h r xs duty ruble,a.other,a.basis,a.notice,r.evidence.awareness⟩,
    r.through,r.through,(reading,a.early)⟩

/-- Оба параграфа применяются к тому же результату, что и исходная ведомость.
Сверка с запретом не вводится в предпосылки. -/
theorem joint :
    run h r ev xs d duty ruble q n a reading = some (u,o) ↔
      (∃ v, Joined h r ev xs d duty ruble q n a reading u o v) ∧
      Witness (AssignedBar.model P Unit) (facts h r xs duty ruble a reading) o := by
  rw [common]
  refine ⟨fun j => ⟨j,?_⟩,And.left⟩
  obtain ⟨_,fresh,_,posted,_⟩ := j
  exact (AssignedBar.witness (facts h r xs duty ruble a reading) o ⟨fresh.1,rfl⟩).mpr posted

theorem unchanged :
    check h r ev xs d duty ruble q n a reading = run h r ev xs d duty ruble q n a reading := by
  cases e : run h r ev xs d duty ruble q n a reading with
  | none => simp [check,e]
  | some pair =>
    obtain ⟨x,y⟩ := pair
    obtain ⟨all,_⟩ := (joint ..).mp e
    obtain ⟨_,f,_,posted,_⟩ := all
    exact (exact ..).mpr ⟨(common ..).mp e,(compatible ..).mpr
      (AssignedBar.barred (facts h r xs duty ruble a reading) y ⟨f.1,rfl⟩ posted)⟩

theorem original_preserved (valid : run h r ev xs d duty ruble q n a reading = some (u,o))
    (ban : expired r a) : o.holderRemaining = u.successor ∧ o.applied = 0 := by
  have checked := (unchanged h r ev xs d duty ruble q n a reading).trans valid
  have empty := (compatible ..).mp ((exact ..).mp checked).2 ban
  exact ⟨preserved _ _ _ _ _ _ _ _ _ _ _ _ _ checked ban,by
    simp [AssignedSetoff.Result.applied,Setoff.Result.applied,empty]⟩

end Obligations.Audit.SellerBar
