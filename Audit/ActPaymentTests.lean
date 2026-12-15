import Audit.ActPaymentReview
import Audit.ArchiveChangeTests

namespace Obligations.Audit.ActPaymentTests
open ActPayments ArchiveChangeTests ArchiveCalendar ArchiveChanges ArchivePeriods
open ArchiveChangeReview (options dates claims chosen)
open ArchiveRevisionTests (report)
open CourtArchiveRealization

def broken := [{last with previous := some "III"},again,cancel,adjust,original]

theorem windows :
    audit base broken sample ⟨6,0⟩ = .consistent ∧
    audit base broken sample ⟨7,0⟩ = .invalid ∧
    audit base events [after 1 21,after 2 22] ⟨5,1⟩ = .consistent ∧
    audit base events [after 1 21,after 2 22] ⟨5,2⟩ = .conflict ∧
    audit base events sample ⟨7,0⟩ = .consistent :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

def line (d : Detail) := (rowAt base events sample d.toObservation).map fun v =>
  (v,ledger v .closing)

theorem totals :
    sample.map line = [.ok (some ⟨20,4⟩,some 16),.ok (some ⟨30,4⟩,some 26),
      .ok (some ⟨25,4⟩,some 21),.ok (some ⟨25,4⟩,some 21),
      .ok (some ⟨20,4⟩,some 16),.ok (some ⟨33,4⟩,some 29)] := rfl

theorem different (o : Option String → Outcome) (w : Realizes base events (dates sample) o)
    (p : ∀ t, let d := dates sample t
              let x := o (key events d.known)
              claims sample t x.choice (x.balances d.cut d.known)) :
    (o (some "III")).choice ≠ (o (some "V")).choice := by
  have ok := ((ArchiveChangeReview.consistent_iff ..).mp audit_cases.1).1
  have forced (t : Detail) (m : t ∈ sample) (k : Option String) (e : key events t.known = k)
      (n : Nat) (one : options base events sample k = [n]) : (o k).choice = some n := by
    subst k
    let i : ArchiveChangeReview.Member sample := ⟨t,m⟩
    let j := key events t.known
    have z := p i
    change ArchiveReview.statement t (o j).choice ((o j).balances t.cut t.known) at z
    obtain ⟨_,_,eq,_⟩ := z
    cases a : (o j).choice with
    | none =>
      have v := determined _ _ (ok.2.2 i) _ (w i)
      change (o j).balances t.cut t.known = (canonical _ (o j).choice).balances t.cut t.known at v
      rw [a,eq] at v
      contradiction
    | some b =>
      have mem : b ∈ options base events sample j := by
        apply (ArchiveReview.accepted_iff _ _ (ArchiveChangeReview.good _ _ _ ok j) b).mpr
        refine ⟨o j,a,(w i).1,?_⟩
        intro u mu
        obtain ⟨um,h⟩ := (ArchiveChangeReview.member ..).mp mu
        rw [← h,resolve base events ok.2.1 u.toObservation]
        exact ⟨w ⟨u,um⟩,p ⟨u,um⟩⟩
      change options base events sample j = [n] at one
      simp [one] at mem
      exact congrArg some mem
  rw [forced (after 1 21) (by simp [sample]) (some "III") rfl 25 audit_cases.2.1,
      forced (report 7 0 29) (by simp [sample]) (some "V") rfl 33 audit_cases.2.2.1]
  decide

end Obligations.Audit.ActPaymentTests
