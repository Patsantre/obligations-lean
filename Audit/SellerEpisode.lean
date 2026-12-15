import Audit.SellerDays
import Audit.WireTotals

namespace Obligations.Audit.SellerEpisode
open Consistency Composition RecipientPayment PaymentAllocation FundedSeries SellerDays
open EpisodeSource Damages
open PenaltyConsistency (CourtHistory)
open ClaimTransfer.Bargain (Attribution)
open Repeated.AwardsLedger (Snapshot view)
variable {D K P I Q R : Type} {s : Sales K P I} {t : Tender s}
variable [DecidableEq D] [DecidableEq K] [DecidableEq P]
variable (h : ThirdPartyClaims.History t Q R) (r : Register D K P)
variable (ev : List (Attribution K P)) (xs : FundedApplications.Input K P)
variable (d : Source K P) (duty ruble : K)

def references := (receipt h r).receiptId :: r.payments.map ClaimTransfer.Entry.id

def aligned :=
  let c := s.contract t.contract
  let ref := d.claim.ref
  c.id = ref.contract ∧ duty = ref.duty ∧ ref.debtor = s.buyer ∧ ref.creditor = s.seller ∧
  c.dueDay + 1 = ref.occurred.day ∧ d.archive.market.currency = ruble ∧
  d.hearing.currency = ruble ∧ d.interest.account.currency = ruble ∧
  (ThirdPartyReceipt.initial (receipt h r)).delayInterest = 0 ∧
  (receipt h r).receiptId ∉ r.payments.map ClaimTransfer.Entry.id ∧
  WireClaims.separate (references h r) (WireClaims.ids d)

instance : Decidable (aligned h r d duty ruble) := by unfold aligned; dsimp only; infer_instance

def left : Projection CourtHistory Penalty.MinimumUnitReading (FundedApplications.Input K P) Unit :=
  ⟨fun _ => xs,fun _ => ()⟩

variable (q : AwardArchive.Request) (f : Damages.File K P) (snap : Snapshot K P)
  (rows : List (Damages.Receipt K P)) (price : DefaultInterest.Priced) (n z : Nat)

def right := EpisodeParagraphs.joint (source h r xs d) q f snap rows price n z

abbrev Sanctions := (MeasuredSanctions.Result K P × Loss × Nat) × EpisodeParagraphs.Evidence d

def agree (_ : Assessment CourtHistory Penalty.MinimumUnitReading) (o : Report h r) (u : Sanctions d) :=
  let observedBase := breach h r (observed h r o)
  let src := source h r xs d
  (tariff src q).incident.breachOn = observedBase ∧
  (interest src q).account.incident.breachOn = observedBase ∧
  (∀ row ∈ f.receipts, row.id ∉ references h r) ∧
  ResidualInterest.balances (view d.hearing snap) snap.ledger.file
    (interest (install h r d (observed h r o)) q) n = .ok (u.1.1.journal rows)

def pair := Composition.model (principal h r ev) (right h r xs d q f snap rows price n z)
  (left xs) Projection.identity (agree h r xs d q f snap rows n)

def model :=
  let m := pair h r ev xs d q f snap rows price n z
  {m with admissible := fun a => aligned h r d duty ruble ∧ m.admissible a}

theorem distinct (scope : aligned h r d duty ruble)
    (qualified : Qualified (source h r xs d) q f (liability (source h r xs d) q)) :
    ∀ row ∈ f.receipts, row.id ∉ references h r := by
  intro row mem id
  have separate := (WireClaims.separate_iff ..).mp scope.2.2.2.2.2.2.2.2.2.2
  have eq : f.receipts = d.archive.receipts := (file_identity _ _ _ _ qualified).2.2.1
  rw [eq] at mem
  exact separate _ id (List.mem_map.mpr ⟨row,mem,rfl⟩)

theorem agree_on (a : Assessment CourtHistory Penalty.MinimumUnitReading)
    (valid : (model h r ev xs d duty ruble q f snap rows price n z).admissible a)
    (o : Report h r) (u : Sanctions d)
    (l : Witness (principal h r ev) (left xs a) o)
    (p : Witness (right h r xs d q f snap rows price n z) a u) :
    agree h r xs d q f snap rows n a o u := by
  obtain ⟨scope,prior,next⟩ := valid
  have dates := prior.1
  have eq : left xs a = input r xs := by
    have e : a.cut = r.through := dates.1
    have k : a.knownThrough = r.through := dates.2.1
    change Assessment.mk xs a.cut a.knownThrough () = _
    rw [e,k]; rfl
  rw [eq] at l
  obtain ⟨one,two⟩ := one_base h r ev xs d o l q
  refine ⟨one,two,distinct h r xs d duty ruble q f scope next.2.1.2.2,?_⟩
  rw [← SellerDays.exact h r ev xs o l]
  exact ((Composition.witness_iff ..).mp p).2.2.2.2.2.1

theorem realizable : JointlyRealizable (model h r ev xs d duty ruble q f snap rows price n z) := by
  intro a valid
  obtain ⟨o,l⟩ := FundedJoint.realizable h r ev _ (left xs a) valid.2.1
  obtain ⟨u,p⟩ := EpisodeParagraphs.joint_realizable (source h r xs d) q f snap rows price n z a valid.2.2
  exact ⟨(o,u),(Composition.witness_iff ..).mpr
    ⟨l,p,agree_on h r ev xs d duty ruble q f snap rows price n z a valid o u l p⟩⟩

end Obligations.Audit.SellerEpisode
