import Audit.SellerEpisode
import Audit.SellerCheck

namespace Obligations.Audit.SellerSearch
open Consistency Composition RecipientPayment PaymentAllocation FundedSeries SellerDays
open EpisodeSource Damages SellerEpisode
open ClaimTransfer.Bargain (Attribution)
open Repeated.AwardsLedger (Snapshot view)
open MeasuredSearch (Query Row)
open CourtAwardCandidates (Verdict)
open CourtInterestSettlement (AmountsDue)
variable {D K P I Q R : Type} {s : Sales K P I} {t : Tender s}
variable [DecidableEq D] [DecidableEq K] [DecidableEq P]
variable (h : ThirdPartyClaims.History t Q R) (r : Register D K P)
variable (ev : List (Attribution K P)) (xs : FundedApplications.Input K P)
variable (d : Source K P) (duty ruble : K) (q : Query)

def clock := q.request.cut = r.through ∧ q.request.known = r.through
instance : Decidable (clock r q) := by unfold clock; infer_instance

inductive Error (K : Type) where
  | scope | time | principal | episode (e : EpisodeSearch.Problem K)

def read : Except (Error K) (Row K P) :=
  if ¬ aligned h r d duty ruble then .error .scope else
  if ¬ clock r q then .error .time else
  if !SellerCheck.ready h r ev xs then .error .principal else
  (EpisodeSearch.read (source h r xs d) q).mapError Error.episode

theorem read_iff (row : Row K P) :
    read h r ev xs d duty ruble q = .ok row ↔
      aligned h r d duty ruble ∧ clock r q ∧
      (principal h r ev).admissible (input r xs) ∧ EpisodeSearch.read (source h r xs d) q = .ok row := by
  have adm : SellerCheck.ready h r ev xs = true ↔ (principal h r ev).admissible (input r xs) :=
    (SellerCheck.ready_iff ..).trans ⟨FundedApplications.admissible h r ev _ _,And.left⟩
  rw [← adm]
  unfold read
  by_cases a : aligned h r d duty ruble
  · by_cases c : clock r q
    · cases SellerCheck.ready h r ev xs <;> cases EpisodeSearch.read (source h r xs d) q <;>
        simp [a,c,Except.mapError]
    · simp [a,c]
  · simp [a]

variable (n : Nat) (v : AmountsDue)

def Joint :=
  let src := source h r xs d
  let req := q.request
  clock r q ∧ ∃ f snap rows price z,
    Qualified src req f (liability src req) ∧
    ResidualArchive.load src.hearing (tariff src req) f req = .ok (snap,rows) ∧
    ResidualInterest.Priced (view src.hearing snap) snap.ledger.file (interest src req) price ∧
    let m := SellerEpisode.model h r ev xs d duty ruble req f snap rows price n z
    let a := (view src.hearing snap).assessment
    m.admissible a ∧ ∃ out, Witness m a out ∧ out.2.1.1.journal rows = v ∧
      SanctionDates.fits req.observed q.limits v

theorem statement : Joint h r ev xs d duty ruble q n v ↔
    aligned h r d duty ruble ∧ clock r q ∧ (principal h r ev).admissible (input r xs) ∧
    WireTotals.Statement (source h r xs d) q n v := by
  let src := source h r xs d
  have same (snap : Snapshot K P) (c : clock r q)
      (cut : snap.cut = q.request.cut) (known : snap.known = q.request.known) :
      left xs (view src.hearing snap).assessment = input r xs := by
    change Assessment.mk xs snap.cut snap.known () = _
    rw [cut,known,c.1,c.2]; rfl
  constructor
  · rintro ⟨c,f,snap,rows,price,z,qualified,load,rated,⟨scope,prior,adm⟩,out,w,eq,fit⟩
    have link := ResidualArchive.loaded _ _ _ _ _ _ load
    rw [same snap c link.cut link.known] at prior
    exact ⟨scope,c,prior,f,snap,rows,price,z,qualified,load,rated,adm,out.2,
      ((Composition.witness_iff ..).mp w).2.1,eq,fit⟩
  · rintro ⟨scope,c,prior,f,snap,rows,price,z,qualified,load,rated,adm,u,w,eq,fit⟩
    have link := ResidualArchive.loaded _ _ _ _ _ _ load
    let a := (view src.hearing snap).assessment
    have valid : (principal h r ev).admissible (left xs a) := by
      rw [same snap c link.cut link.known]; exact prior
    obtain ⟨o,l⟩ := FundedJoint.realizable h r ev _ _ valid
    have joint : (SellerEpisode.model h r ev xs d duty ruble q.request f snap rows price n z).admissible a :=
      ⟨scope,valid,adm⟩
    exact ⟨c,f,snap,rows,price,z,qualified,load,rated,joint,(o,u),
      (Composition.witness_iff ..).mpr ⟨l,w,agree_on _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ joint o u l w⟩,eq,fit⟩

theorem exact (row : Row K P) (ok : read h r ev xs d duty ruble q = .ok row) :
    Joint h r ev xs d duty ruble q n v ↔
      MeasuredSearch.assess row (some n) = .confirmed ∧
      WireTotals.amount (source h r xs d) q n = some v := by
  obtain ⟨scope,c,adm,run⟩ := (read_iff ..).mp ok
  have id := (EpisodeSearch.read_ok _ _ _ run).1
  have eval := EpisodeSearch.assess_iff _ _ (by rw [id]; exact run) (some n)
  rw [id] at eval
  rw [statement,WireTotals.exact_amount,eval]
  simp only [scope,c,adm,true_and]

structure Summary where
  seller : Nat
  successor : Nat
  discharged : Nat
  charges : AmountsDue
  deriving DecidableEq

def Summary.toSeller (u : Summary) := u.seller + u.charges.total

def summary (z : ClaimTransfer.ChainState K P face) : Summary :=
  ⟨z.account.retained,z.account.holderBalance,z.account.discharged,v⟩

def compute : Option Summary := do
  let row ← (read h r ev xs d duty ruble q).toOption
  match MeasuredSearch.assess row (some n) with
  | .confirmed =>
    let z ← (TurnoverCalendar.ledger (book h r) xs r.through).toOption
    let charges ← WireTotals.amount (source h r xs d) q n
    return summary charges z
  | _ => none

def Total (u : Summary) :=
  Joint h r ev xs d duty ruble q n u.charges ∧
  ∃ (ok : Ready h r) (o : Report h r), Witness (principal h r ev) (input r xs) o ∧
    summary u.charges (o.views (last h r ok)).state = u

theorem computed (row : Row K P) (ok : read h r ev xs d duty ruble q = .ok row) (u : Summary) :
    compute h r ev xs d duty ruble q n = some u ↔ Total h r ev xs d duty ruble q n u := by
  obtain ⟨_,_,valid,_⟩ := (read_iff ..).mp ok
  have good : Ready h r := valid.1.2.2.1
  obtain ⟨o,w⟩ := FundedJoint.realizable h r ev (cutoff h r) (input r xs) valid
  let j := last h r good
  let state := (o.views j).state
  have found : TurnoverCalendar.ledger (book h r) xs r.through = .ok state := by
    have e : TurnoverCalendar.ledger (book h r) xs (cutoff h r j) = .ok state :=
      ((ParagraphSources.Applications.dated_iff ..).mp w).1.2.2 j |>.2.1
    rw [endTime] at e
    exact e
  have readout : compute h r ev xs d duty ruble q n = some u ↔
      MeasuredSearch.assess row (some n) = .confirmed ∧
      WireTotals.amount (source h r xs d) q n = some u.charges ∧ summary u.charges state = u := by
    cases how : MeasuredSearch.assess row (some n) <;>
      simp only [compute,ok,Except.toOption,bind,Option.bind,how,found,pure] <;> try simp
    cases val : WireTotals.amount (source h r xs d) q n <;> simp
    constructor
    · rintro rfl; exact ⟨rfl,rfl⟩
    · rintro ⟨rfl,eq⟩; exact eq
  rw [readout,Total,exact _ _ _ _ _ _ _ _ _ _ _ ok]
  constructor
  · rintro ⟨v1,v2,v3⟩
    exact ⟨⟨v1,v2⟩,good,o,w,v3⟩
  · rintro ⟨⟨v1,v2⟩,_,other,proof,eq⟩
    have same := (FundedJoint.unique_views h r ev _ _ valid o other w proof).2.1
    refine ⟨v1,v2,?_⟩
    dsimp only [state]
    rw [same]
    exact eq

theorem conserved (u : Summary) (ok : Total h r ev xs d duty ruble q n u) :
    u.toSeller + u.successor + u.discharged =
      (ThirdPartyReceipt.initial (receipt h r)).principal + u.charges.total := by
  obtain ⟨_,good,o,_,eq⟩ := ok
  let a := (o.views (last h r good)).state.account
  have held : u.seller = a.retained := congrArg Summary.seller eq.symm
  have rest : u.successor = a.remaining - a.retained := congrArg Summary.successor eq.symm
  have ended : u.discharged = a.discharged := congrArg Summary.discharged eq.symm
  have balance := a.balanced
  have bound := a.withinRemaining
  unfold Summary.toSeller
  omega

theorem loadable (w : Joint h r ev xs d duty ruble q n v) :
    ∃ row, read h r ev xs d duty ruble q = .ok row := by
  let src := source h r xs d
  obtain ⟨scope,c,adm,f,snap,rows,price,z,qualified,load,rated,_⟩ :=
    (statement ..).mp w
  have status := EpisodeParagraphs.liable src q.request f snap rows _ qualified
    (ResidualArchive.loaded _ _ _ _ _ _ load)
  have ok : qualify src q.request = .ok (f,.liable) :=
    (qualify_iff ..).mpr (by rw [← status]; exact qualified)
  let law := tariff src q.request
  let terms := interest src q.request
  let row : Row K P := ⟨q,snap,rows,price⟩
  have measured : MeasuredSearch.read src.hearing law f terms q = .ok row := by
    have readLedger : ResidualArchive.load src.hearing law f q.request = .ok (snap,rows) := load
    have applies : terms.agreement.applies.atTime snap.known = some true := rated.2.2.1
    have priced : terms.account.price snap.ledger.file terms.pricing snap.cut snap.known = .ok price :=
      rated.2.2.2
    have same : terms.agreement.ref = snap.ledger.file.ref := rated.1
    have together : terms.agreement.mode = .together := rated.2.1
    simp [MeasuredSearch.read,readLedger,Except.mapError,bind,Except.bind,pure,Except.pure,
      same,together,applies,priced,row]
  refine ⟨row,(read_iff ..).mpr ⟨scope,c,adm,?_⟩⟩
  change EpisodeSearch.read src q = .ok row
  simp only [EpisodeSearch.read,ok,Except.mapError,bind,Except.bind]
  change (MeasuredSearch.read src.hearing law f terms q).mapError _ = _
  rw [measured]; rfl

theorem compute_iff (u : Summary) :
    compute h r ev xs d duty ruble q n = some u ↔ Total h r ev xs d duty ruble q n u := by
  constructor
  · intro hit
    cases e : read h r ev xs d duty ruble q with
    | error _ => simp [compute,e,Except.toOption] at hit
    | ok row => exact (computed _ _ _ _ _ _ _ _ _ row e u).mp hit
  · intro w
    obtain ⟨row,run⟩ := loadable _ _ _ _ _ _ _ _ _ _ w.1
    exact (computed _ _ _ _ _ _ _ _ _ row run u).mpr w

theorem unique (u w : Summary) (a : Total h r ev xs d duty ruble q n u)
    (b : Total h r ev xs d duty ruble q n w) : u = w :=
  Option.some.inj (((compute_iff ..).mpr a).symm.trans ((compute_iff ..).mpr b))

end Obligations.Audit.SellerSearch
