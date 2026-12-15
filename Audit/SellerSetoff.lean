import Audit.SellerJoint
import Audit.SetoffAmountConsistency

namespace Obligations.Audit.SellerSetoff
open Consistency Composition RecipientPayment PaymentAllocation FundedSeries SellerDays
open EpisodeSource Damages SellerEpisode SellerSearch
open ClaimTransfer.Bargain (Attribution)
open MeasuredSearch (Query)
variable {D P I Q R : Type} {s : Sales String P I} {t : Tender s}
variable [DecidableEq D] [DecidableEq P]
variable (h : ThirdPartyClaims.History t Q R) (r : Register D String P)
variable (ev : List (Attribution String P)) (xs : FundedApplications.Input String P)
variable (d : Source String P) (duty ruble : String) (q : Query) (n : Nat)

structure Request (P : Type) where
  other : Discharge.Book String P
  basis : AssignedSetoff.Basis P
  notice : Setoff.Notice P
  early : AssignedSetoff.EarlyScope := .unresolved

def price : ClaimTransfer.Denominated P Unit :=
  let c := s.contract t.contract
  ⟨chain h r (NoticeCalendar.current (book h r) xs r.through),c.id,c.dueDay,.money ruble,duty⟩

variable (a : Request P) (reading : AssignedSetoff.Reading)
variable (u : Summary) (o : AssignedSetoff.Result P)

def fresh := a.notice.delivered = some r.through ∧
  a.notice.id ∉ references h r ∧ a.notice.id ∉ WireClaims.ids d

instance : Decidable (fresh h r d a) := by unfold fresh; infer_instance

noncomputable def post := AssignedSetoff.assessOn (price h r xs duty ruble) a.other a.basis a.notice
  reading r.evidence.awareness a.early

/-- Последний срез. Начисления зафиксированы до заявления. -/
noncomputable def run (mode := AssignedSetoff.Reading.sarbash2016) : Option (Summary × AssignedSetoff.Result P) := do
  if ¬ fresh h r d a then none else
    let before ← compute h r ev xs d duty ruble q n
    let .ok (some after) := post h r xs duty ruble a mode | none
    return (before,after)

theorem accepted :
    run h r ev xs d duty ruble q n a reading = some (u,o) ↔
      fresh h r d a ∧ compute h r ev xs d duty ruble q n = some u ∧
        post h r xs duty ruble a reading = .ok (some o) := by
  unfold run
  by_cases f : fresh h r d a
  · cases compute h r ev xs d duty ruble q n <;>
      cases post h r xs duty ruble a reading with
      | error => simp [f]
      | ok x => cases x <;> simp [f]
  · simp [f]

def Joined (v : String → Nat) :=
  fresh h r d a ∧ SellerJoint.Realized h r ev xs d duty ruble q n u v ∧
  post h r xs duty ruble a reading = .ok (some o) ∧
  o.retained = u.seller ∧ o.holderBefore = u.successor ∧
  Witness (SetoffAmountConsistency.model P) ⟨o,r.through,r.through,()⟩
    (o.ledger.applied a.notice.id,o.holderRemaining)

theorem common :
    run h r ev xs d duty ruble q n a reading = some (u,o) ↔
      ∃ v, Joined h r ev xs d duty ruble q n a reading u o v := by
  rw [accepted]
  constructor
  · rintro ⟨f,c,p⟩
    obtain ⟨v,j⟩ := (SellerJoint.common ..).mp c
    obtain ⟨_,good,out,w,eq⟩ := (compute_iff ..).mp c
    obtain ⟨cut,state,delivery,snapshot,notice,_,_,_,_,retained,share⟩ :=
      AssignedSetoff.assessed_on (price h r xs duty ruble) a.other a.basis a.notice
        reading r.evidence.awareness a.early o p
    have stamp := Option.some.inj (delivery.symm.trans f.1)
    subst cut
    have found := ((ParagraphSources.Applications.dated_iff ..).mp w).1.2.2 (last h r good) |>.2.1
    rw [endTime] at found
    have same := Except.ok.inj (found.symm.trans snapshot)
    rw [same] at eq
    obtain ⟨⟨amount,left⟩,cert⟩ := SetoffAmountConsistency.assignment_realizable
      (⟨o,r.through,r.through,()⟩ : Assessment _ Unit) trivial
    have amountEq : amount = o.applied := cert.1.1
    have leftEq : left = o.holderRemaining := (cert.2 () () (.leftWithHolder _) rfl).symm
    have idEq : o.applied = o.ledger.applied a.notice.id := by
      simp [AssignedSetoff.Result.applied,notice]
    exact ⟨v,f,j,p,retained.trans (congrArg Summary.seller eq),
      share.trans (congrArg Summary.successor eq),amountEq.trans idEq ▸ leftEq ▸ cert⟩
  · rintro ⟨v,f,j,p,_⟩
    exact ⟨f,(SellerJoint.common ..).mpr ⟨v,j⟩,p⟩

theorem conserved (ok : run h r ev xs d duty ruble q n a reading = some (u,o)) :
    u.toSeller + o.holderRemaining + o.ledger.applied a.notice.id + u.discharged =
      (ThirdPartyReceipt.initial (receipt h r)).principal + u.charges.total := by
  obtain ⟨_,_,_,_,_,share,w⟩ := (common ..).mp ok
  have bal := SellerSearch.conserved _ _ _ _ _ _ _ _ _ _ ((compute_iff ..).mp ((accepted ..).mp ok).2.1)
  have sum : o.ledger.applied a.notice.id + o.holderRemaining = o.holderBefore := w.1.2.1
  omega

/-- Смена трактовки оставляет неизменной исходную ведомость. -/
theorem readings (second : AssignedSetoff.Reading) (u' : Summary) (o' : AssignedSetoff.Result P)
    (one : run h r ev xs d duty ruble q n a reading = some (u,o))
    (two : run h r ev xs d duty ruble q n a second = some (u',o')) :
    u = u' ∧ o.retained = o'.retained ∧ o.holderBefore = o'.holderBefore ∧
      (o.holderRemaining = o'.holderRemaining ↔
        o.ledger.applied a.notice.id = o'.ledger.applied a.notice.id) := by
  have eq := Option.some.inj (((accepted ..).mp one).2.1.symm.trans ((accepted ..).mp two).2.1)
  subst u'
  obtain ⟨_,_,_,_,kept,held,_⟩ := (common ..).mp one
  obtain ⟨_,_,_,_,kept',held',_⟩ := (common ..).mp two
  have b := conserved _ _ _ _ _ _ _ _ _ _ _ _ _ one
  have b' := conserved _ _ _ _ _ _ _ _ _ _ _ _ _ two
  exact ⟨rfl,kept.trans kept'.symm,held.trans held'.symm,by omega⟩

end Obligations.Audit.SellerSetoff
