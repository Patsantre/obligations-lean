import Audit.BookClaimBookParts
namespace Obligations.Audit.BookClaimBookCheck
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

open BookClaimBook BookClaimBookParts
open BookClaimSetoffJoint

def entries (z used : Nat) : List Setoff.Match :=
  if used = 0 then [] else [⟨"n",day 12,day 20,0,z,used,(main.contract,main.duty)⟩]

def check (k z used : Nat) (l : Setoff.Result String) : Bool :=
  let left := 30*k-z-used
  l.asOf == day 20 && l.entries == entries z used && l.applied "n" == used &&
  (l.remaining main (day 11)).toOption == some (261*k) &&
  (l.remaining price (day 11)).toOption == some (90*k) &&
  (l.remaining main (day 12)).toOption == some left &&
  (l.remaining main (day 20) (.part ⟨0,30*k⟩)).toOption == some left &&
  (l.remaining main (day 20) (.part ⟨30*k,290*k⟩)).toOption == some 0 &&
  (l.remaining price (day 20)).toOption == some 0 &&
  (l.remaining reverseKey (day 20)).toOption == some (k-used) &&
  (l.book.performanceCredits main .whole (day 20) l.asOf).toOption ==
    some [⟨day 11,29*k⟩,⟨day 12,231*k+z⟩] &&
  (l.book.performanceCredits price .whole (day 20) l.asOf).toOption ==
    some [⟨day 11,10*k⟩,⟨day 12,90*k⟩]

def readBack (k z : Nat) (s : Timing) (law pact : Option Bool) (a : Reading) :=
  (post (file k z s law pact) a).toOption.map fun l =>
    let used := l.applied "n"
    (used,check k z used l)

def agreement (k z : Nat) (s : Timing) (law pact : Option Bool) (a : Reading) :=
  readBack k z s law pact a =
    (BookClaimSetoff.posted s law pact a).toOption.map (fun q => (k*q,true))

theorem reconcile (t : Trial data) (s : Timing) (law pact : Option Bool) (a : Reading)
    (h : agreement t.k t.z s law pact a) (used : Nat) (done : Bool) :
    (readBack t.k t.z s law pact a = some (used,true) ∧
      (done = true ↔ 30*t.k-t.z-used = 0)) ↔
    ∃ q, outcome s law pact a t q used done := by
  have eq : ∀ q, BookClaimSetoff.posted s law pact a = .ok q →
      (outcome s law pact a t q used done ↔
        t.k*q = used ∧ (done = true ↔ 30*t.k-t.z-used = 0)) := by
    intro q p
    have b := (one ..).mp p
    rw [classify,and_iff_right b]
    obtain ⟨_,_,_,le⟩ := balances t
    have := t.pos
    rcases b with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> cases done <;> simp <;> omega
  unfold agreement at h
  rw [h]
  cases e : BookClaimSetoff.posted s law pact a with
  | error why =>
    simp [Except.toOption]
    intro q o
    exact nomatch e.symm.trans o.1
  | ok q =>
    simp only [Except.toOption,Option.map,Option.some.injEq,Prod.mk.injEq,and_true]
    constructor
    · exact fun v => ⟨q,(eq q e).mpr v⟩
    · rintro ⟨p,v⟩
      have same := Except.ok.inj (e.symm.trans v.1)
      subst p
      exact (eq q e).mp v

end Obligations.Audit.BookClaimBookCheck
