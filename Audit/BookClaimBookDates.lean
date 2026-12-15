import Audit.BookClaimBookTests
namespace Obligations.Audit.BookClaimBookDates
open BookClaimSetoff (Timing basisDay)
open BookClaimSetoffCase (data link u balances)
open BookClaimMixedTests (r)
open BookClaimRationalOrder (Trial)
open BookClaimCessionTests (buyer)
open BookOverdue (day)
open BookPointLinks (Receipt)
open BookClaimOpening (Key source)
open AssignedSetoff (Reading)
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

open BookClaimBook
variable (k z : Nat) (law pact : Option Bool)
abbrev dated := file k z .maturity law pact
theorem calendar : (dated k z law pact).notice.activeCalendar (dated k z law pact).counter =
    .ok [⟨day 12,k⟩] := by
  change (do
    if 0+k != k then throw .scope
    return [⟨day 12,k⟩] : Except (Damages.Issue String) (List Delay.Entry)) = _
  simp
  rfl

def eligible (s : Timing) (a : Reading) :=
  let x := file k z s law pact
  AssignedSetoff.eligible a x.notice x.counter x.basis x.cut (some u.money.whenPaid)

theorem date (a : Reading) :
    eligible k z law pact .maturity a = .ok (if a = .plenum54 then k else 0) := by
  unfold eligible AssignedSetoff.eligible
  have cal := calendar k z law pact
  unfold dated at cal
  dsimp only
  rw [cal]
  cases a <;> first | rfl | (simp [bind,Except.bind,Except.mapError,pure,Except.pure]; rfl)

theorem timing (s : Timing) (a : Reading) :
    eligible k z law pact s a = .ok (match s,a with
      | .basis,.inclusive322 | _,.plenum54 => k
      | _,_ => 0) := by
  cases s with
  | basis => cases a <;> rfl
  | maturity => rw [date]; cases a <;> rfl

theorem unchanged (s : Timing) (a : Reading)
    (bar : a = .sarbash2016 ∨ a = .inclusive322 ∧ s = .maturity) :
    post (file k z s law pact) a = .ok (file k z s law pact).prior := by
  have zero : eligible k z law pact s a = .ok 0 := by
    rw [timing]
    rcases bar with rfl | ⟨rfl,rfl⟩
    · cases s <;> rfl
    · rfl
  unfold eligible at zero
  unfold post BookStrict.recorded AssignedSetoff.postAtBoundary
  rw [zero]
  simp [bind,Except.bind,pure,Except.pure,AssignedSetoff.activePortion,AssignedSetoff.intersect,file]

theorem strict (s : Timing) :
    post (file k z s law pact) .sarbash2016 =
      .ok ⟨day 20,(file k z s law pact).book,[]⟩ :=
  unchanged k z law pact s _ (.inl rfl)

open BookClaimSetoffJoint

theorem strictOutcome (t : Trial data) (s : Timing) (used : Nat) (done : Bool) :
    (∃ q, outcome s law pact .sarbash2016 t q used done) ↔
    (post (file t.k t.z s law pact) .sarbash2016).toOption.map
      (fun l => l.applied "n") = some used ∧ done = false ∧
    0 < t.last.acquired-used := by
  have pos : 0 < t.last.acquired := by
    obtain ⟨_,_,e,b⟩ := balances t
    have := t.pos
    omega
  rw [strict]
  change _ ↔ some 0 = some used ∧ done = false ∧ 0 < t.last.acquired-used
  simp [classify,banned,enabled]
  constructor
  · rintro ⟨rfl,h⟩
    exact ⟨rfl,h,pos⟩
  · rintro ⟨rfl,h,_⟩
    exact ⟨rfl,h⟩

end Obligations.Audit.BookClaimBookDates
