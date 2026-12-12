import Audit.WireTotals
import Audit.WireClaims
import Audit.WireEpisode
import Audit.EpisodeSearch
import Audit.LossParagraphs
import Audit.MeasuredSearch
import Audit.ResidualTests
import Audit.SanctionDates
import Audit.ResidualInterest
import Audit.SanctionReconciliation

namespace Obligations.Audit.ResidualInterestTests
open Consistency Damages ResidualInterest CourtAwardHistory.Examples CourtOffsetConsistency

private def h : Hearing String String :=
  {hearing with
    ref := {hearing.ref with occurred := ⟨2,0⟩},throughTime := ⟨2,0⟩,
    assessment := {hearing.assessment with cut := ⟨4,0⟩,knownThrough := ⟨4,0⟩}}

private def incident : Penalty.Incident String String :=
  ⟨h.ref.duty,h.ref.debtor,h.ref.creditor,.contract,fun d => if d = 2 then some 1000 else none,
    fun _ => .liable⟩
private def tariff : TariffFile String String :=
  ⟨⟨incident,terms.clause,40,0,false,false,rfl⟩,h.ref,h.currency⟩
private def t : Terms String String :=
  ⟨{ref := h.ref,ground := .latePayment,currency := h.currency,district := "округ",
    incident := ⟨h.ref.duty,h.ref.debtor,h.ref.creditor,.contract,
      fun d => if 2 ≤ d then some 1000 else none,fun _ => .liable⟩,
    completeThrough := ⟨4,0⟩,
    rates := ⟨0,1,h.currency,fun _ => .common,fun _ _ _ => none,fun _ => some 3650,
      fun _ _ _ => none,fun _ => none⟩},{},
    ⟨h.ref,.agreement "совместное взыскание",.together,.decided true ⟨1,0⟩⟩⟩
private def f : File String String :=
  {beforeDecision.ledger.file with ref := h.ref,completeThrough := ⟨4,0⟩,limit := .inAdvance 1 .pending}
private def receipt : Receipt String String :=
  ⟨h.ref,"платёж",h.currency,⟨3,0⟩,⟨3,0⟩,.paidInterest395,5⟩
private def request : AwardArchive.Request := ⟨⟨4,0⟩,⟨4,0⟩,AwardArchive.unrestricted⟩

example : f.boundedDamages 20 request.cut request.known = .error .intentEvidence ∧
    balances h f t 16 = .ok ⟨3,16,1⟩ ∧
    balances h f t 15 = .error (.damages .intentEvidence) ∧
    balances h {f with receipts := [receipt,receipt]} t 16 = .ok ⟨0,15,0⟩ ∧
    balances h f {t with agreement := {t.agreement with mode := .choice}} 16 = .error .penaltyTerms :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩
private def data := (ResidualArchive.load h tariff f request).toOption.get (by rfl)
private def price := (t.account.price f t.pricing request.cut request.known).toOption.get (by rfl)

private theorem accepted : ResidualArchive.load h tariff f request = .ok (data.1,data.2) := rfl
private theorem rated : Priced (Repeated.AwardsLedger.view h data.1) data.1.ledger.file t price :=
  ⟨rfl,rfl,rfl,rfl⟩

example : Outcome h f t price tariff request data.1 data.2 (some 16) ∧
    ¬ Outcome h f t price tariff request data.1 data.2 (some 15) := by
  have eq := exact_at _ _ _ _ _ _ _ _ (ResidualArchive.loaded _ _ _ _ _ _ accepted) rated rfl
  constructor
  · apply (eq _).mpr
    refine ⟨⟨by decide,by decide⟩,?_⟩
    rintro a e
    cases e
    exact ⟨1,rfl⟩
  · intro out
    obtain ⟨z,impossible⟩ := ((eq _).mp out).2 15 rfl
    change Except.error (Issue.intentEvidence (Key := String)) = Except.ok z at impossible
    contradiction

open SanctionProjection

private def archive (extra : Bool) : File String String :=
  let row (id : String) (kind : Credit String) : Receipt String String :=
    ⟨h.ref,id,h.currency,⟨3,0⟩,⟨3,0⟩,kind,1⟩
  let paid := [row "проценты" .paidInterest395,row "неустойка" .paidPenalty]
  {f with limit := .full,receipts := paid ++ if extra then [row "убытки" .paidDamages] else []}

private def sample (extra : Bool) :=
  (ResidualArchive.load h tariff (archive extra) request).toOption.get (by cases extra <;> rfl)
private def snap (e : Bool) := (sample e).1
private def rows (e : Bool) := (sample e).2
private def fits (e : Bool) := Joint h tariff request (snap e) (rows e) t price

private theorem actual (e : Bool) (n : Nat) :
    fits e n ↔ (12 ≤ n ∧ n ≤ 39) ∧ test 3 3 20 ⟨1,1,if e then 1 else 0⟩ n := by
  have read : ResidualArchive.load h tariff (archive e) request = .ok (snap e,rows e) := by
    cases e <;> rfl
  have ratedAt : Priced (Repeated.AwardsLedger.view h (snap e)) (snap e).ledger.file t price := by
    cases e <;> exact ⟨rfl,rfl,rfl,rfl⟩
  have valid : (DefaultInterestConsistency.model String String).admissible
      (interestCase (snap e) (rows e) t price) := by
    cases e <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,by decide,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  unfold fits
  rw [joint_iff _ _ _ _ _ _ _ _ (ResidualArchive.loaded _ _ _ _ _ _ read) ratedAt valid]
  have free : observed request.observed price.accrued.amount (snap e).ledger.loss.net
      (InterestPaymentEvidence.totals (rows e)) n := ⟨trivial,trivial,trivial⟩
  rw [and_iff_left free]
  cases e <;> rfl

example : fits false 18 := by
  apply (actual false 18).mpr
  exact ⟨by decide,rfl,rfl,rfl,by decide⟩

example : balances h (archive true) t 18 = .ok ⟨2,16,0⟩ ∧
    separate 18 20 1 1 = (17,1) ∧ separate 3 20 1 1 = (2,16) :=
  ⟨rfl,rfl,rfl⟩

theorem incompatible : ¬ ∃ n, fits true n := by
  rintro ⟨n,w⟩
  have constraints := ((actual true n).mp w).2
  change max (3+n) 20 - 3 = 18 ∧ _ at constraints
  have eq : n = 18 := by omega
  subst n
  exact (by decide : ¬ (18-1-(1-(20-18)) + 2 ≤ 18)) constraints.2.2.2

example : fromFine 3 20 18 ⟨1,1,1⟩ (17,1) = ⟨2,16,0⟩ ∧
    fromInterest 3 3 20 18 ⟨1,1,1⟩ (2,16) = ⟨2,16,0⟩ := ⟨rfl,rfl⟩

example : revise (0,0) 20 25 27 1 = 1 ∧ revise (0,0) 20 20 27 1 = 6 := ⟨rfl,rfl⟩

theorem reconciled_example : Reconciled h (snap true) (rows true) t price 18 := by
  have read : ResidualArchive.load h tariff (archive true) request = .ok (snap true,rows true) := rfl
  apply reconcile _ _ _ _ _ _ _ _ (ResidualArchive.loaded _ _ _ _ _ _ read)
  · exact ⟨rfl,rfl,rfl,rfl⟩
  · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,by decide,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

namespace TwoDates


private def query (adjust : Bool) (late : Bool) : AwardArchive.Request :=
  let early := if adjust then 17 else 18
  let day : Surety.Moment := if late then ⟨4,0⟩ else ⟨2,0⟩
  let fine := if late then 16 else early
  let loss := if late then 0 else 19-early
  ⟨day,day,⟨fun p => p = fine,fun d => d = loss,fun x => x = fine+loss,False,by
    unfold NatInterval
    exact ⟨by intros; omega,by intros; omega,by intros; omega⟩⟩⟩

private def limits (late : Bool) : SanctionDates.Limits :=
  ⟨fun a => a = if late then 2 else 1,fun v => v = if late then 18 else 20,by
    unfold NatInterval
    exact ⟨by intros; omega,by intros; omega⟩⟩

private def loadAt (adjust : Bool) (late : Bool) :=
  ResidualArchive.load h tariff (archive true) (query adjust late)
private def priceAt (late : Bool) :=
  let q := query false late
  t.account.price (archive true) t.pricing q.cut q.known
private theorem readOk (adjust : Bool) (late : Bool) : (loadAt adjust late).toOption.isSome = true := by
  cases adjust <;> cases late <;> rfl
private theorem priceOk (late : Bool) : (priceAt late).toOption.isSome = true := by
  cases late <;> rfl
private def loaded (adjust : Bool) (late : Bool) := (loadAt adjust late).toOption.get (readOk adjust late)
private def priced (late : Bool) := (priceAt late).toOption.get (priceOk late)

private def explains (adjust : Bool) (late : Bool) :=
  SanctionDates.Verified h tariff (archive true) (query adjust late)
    (loaded adjust late).1 (loaded adjust late).2 t (priced late) (limits late)

private theorem checked (adjust : Bool) (late : Bool) (x : Option Nat) :
    explains adjust late x ↔ SanctionDates.allowed (query adjust late)
      (loaded adjust late).1 (loaded adjust late).2 (priced late) (limits late) x := by
  have read : ResidualArchive.load h tariff (archive true) (query adjust late) =
      .ok ((loaded adjust late).1,(loaded adjust late).2) := by cases adjust <;> cases late <;> rfl
  apply SanctionDates.exact_result _ _ _ _ _ _ _ _ _ (ResidualArchive.loaded _ _ _ _ _ _ read)
  · cases adjust <;> cases late <;> exact ⟨rfl,rfl,rfl,rfl⟩
  · cases adjust <;> cases late <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,by decide,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem consistent : ∀ late, explains false late (some 18) := by
  intro late
  apply (checked ..).mpr
  cases late <;> exact ⟨⟨by decide,by decide⟩,rfl,rfl,rfl,rfl,rfl⟩

theorem individually : explains true false (some 17) ∧ explains true true (some 18) := by
  constructor <;> apply (checked ..).mpr <;> exact ⟨⟨by decide,by decide⟩,rfl,rfl,rfl,rfl,rfl⟩

theorem conflict : ¬ ∃ x, ∀ late, explains true late x := by
  rintro ⟨x,all⟩
  have one := ((checked _ _ _).mp (all false))
  have two := ((checked _ _ _).mp (all true))
  cases x with
  | none => exact one.1
  | some n =>
    have early : (combined 1 20 n ⟨0,0,0⟩).penalty = 17 := one.2.1
    have late : (combined 3 20 n ⟨1,1,1⟩).total = 18 := two.2.2.2.2.2
    rw [combined_total] at late
    simp [combined,CourtInterestSettlement.allocate,CourtInterestSettlement.AmountsDue.total] at early late
    omega

end TwoDates

namespace Capped
open MeasuredSearch
open ResidualTests (Date)
open ResidualTests.Date
open CourtAwardCandidates (Verdict)

private def file (intent : ClaimTransfer.Statutory.Evidence) : File String String :=
  let paid : Receipt String String := ⟨h.ref,"платёж",h.currency,⟨3,0⟩,⟨3,0⟩,.paidPenalty,16⟩
  {f with
    limit := .full,receipts := [paid],
    limitTerms := some ⟨h.ref,some ⟨"закон",false,some 20⟩,some (ResidualTests.clause intent)⟩}

private def known := file (.decided false ⟨1,0⟩)
private def day : Date → Surety.Moment
  | first => ⟨2,0⟩
  | second => ⟨2,1⟩
  | last => ⟨4,0⟩

private def q (i : Date) : Query where
  request := ⟨day i,day i,ResidualTests.obs i⟩
  limits := SanctionDates.unrestricted
  gap := false
  gap_exact := by cases i <;> simp [ResidualTests.obs]
  accept v := match i with
    | first => decide (v.penalty ≤ 16)
    | second => decide (16 ≤ v.penalty)
    | last => decide (v.damages = 0)
  exact := by
    intro v
    cases i <;> simp [SanctionDates.fits,SanctionDates.unrestricted,ResidualTests.obs]

private def decisions (xs : List Date) :=
  (review h tariff known t (xs.map q)).map (fun vs =>
    (vs.filter (fun v => v.2 == .confirmed)).map Prod.fst)

theorem conflict :
    (review h tariff known t [q first,q second,q last]).map
      (fun vs => (vs.length,vs.all (fun v => v.2 == .excluded))) = .ok (28,true) := by rfl

theorem pairs :
    decisions [first,second] = .ok [some 16] ∧
    decisions [first,last] = .ok [some 12] ∧
    (decisions [second,last]).map List.head? = .ok (some (some 17)) := ⟨rfl,rfl,rfl⟩

private def free : Query :=
  ⟨request,SanctionDates.unrestricted,true,by exact iff_of_true rfl trivial,
    fun _ => true,by intro v; exact iff_of_true rfl ⟨trivial,trivial,trivial,trivial,trivial⟩⟩

theorem pending :
    (review h tariff (file .pending) t [free]).map (fun vs => (vs.take 3).map Prod.snd) =
      .ok [.pending .intentEvidence,.confirmed,.confirmed] := by rfl

example : review h tariff known {t with agreement := {t.agreement with mode := .choice}} [free] =
    .error .penaltyTerms := rfl

example : balances h known t 16 = .ok ⟨3,0,1⟩ ∧
    balances h known t 12 = .ok ⟨3,0,0⟩ ∧
    balances h known t 17 = .ok ⟨3,1,0⟩ := ⟨rfl,rfl,rfl⟩

theorem no_common_award :
    ¬ ∃ x, ∀ u ∈ [q first,q second,q last], explains h tariff known t u x :=
  no_solution h tariff known t (q first) [q second,q last] rfl

private theorem solution (i j : Date) (n : Nat)
    (test : (review h tariff known t [q i,q j]).map
      (fun vs => vs.any (fun v => decide (v = (some n,Verdict.confirmed)))) = .ok true) :
    ∀ u ∈ [q i,q j], explains h tariff known t u (some n) := by
  cases run : review h tariff known t [q i,q j] with
  | error err => rw [run] at test; contradiction
  | ok vs =>
    rw [run] at test
    have checks : vs.any (fun v => decide (v = (some n,Verdict.confirmed))) = true := Except.ok.inj test
    obtain ⟨pair,mem,hit⟩ := List.any_eq_true.mp checks
    apply (nonempty_iff _ _ _ _ _ _ _ run _).mp
    have eq : pair = (some n,Verdict.confirmed) := of_decide_eq_true hit
    exact eq ▸ mem

theorem each_pair :
    (∀ u ∈ [q first,q second], explains h tariff known t u (some 16)) ∧
    (∀ u ∈ [q first,q last], explains h tariff known t u (some 12)) ∧
    (∀ u ∈ [q second,q last], explains h tariff known t u (some 17)) :=
  ⟨solution first second 16 rfl,solution first last 12 rfl,solution second last 17 rfl⟩

end Capped

namespace LossCases
open ClaimTransfer.Statutory (Evidence)
open CreditorConduct

private def proof := Evidence.decided true ⟨4,0⟩
private def payment (key : String) (credit : Credit String) (amount : Nat) : Receipt String String :=
  ⟨h.ref,key,h.currency,⟨3,0⟩,⟨3,0⟩,credit,amount⟩
private def restored := payment "возвращено" (.restored "ущерб") 2
private def paid := payment "уплачено" .paidDamages 1
private def review (base : Nat) : Review String String :=
  ⟨h.ref,"снижение",h.currency,.allDamages,⟨3,0⟩,none,
    [.increasedLoss proof proof],some ⟨base,15,⟨4,0⟩⟩⟩
private def reduced (base : Nat) : File String String :=
  {f with
    limit := .full,receipts := [restored,paid,restored],prior404 := [("ущерб",4)],
    creditorConduct := [review base]}
private def fault : CreditorFaultConsistency.History String String :=
  ⟨review 22,.increase proof proof,⟨22,15,⟨4,0⟩⟩,18,4⟩

theorem entry : LossReview.aligned (reduced 22) [paid,restored] request.cut request.known fault := by
  apply (LossReview.candidate_iff ..).mpr
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,by decide,by decide,by decide⟩

theorem no_double_reduction :
    (reduced 22).assessLoss [paid,restored] request.cut request.known = .ok ⟨20,0,2,3⟩ ∧
    balances h (reduced 22) t 12 = .ok ⟨3,11,0⟩ ∧
    ResidualArchive.load h tariff (reduced 18) request = .error (.conflictingEntry "снижение") :=
  ⟨rfl,rfl,rfl⟩

private def trading : Trading := ⟨10,2,6,0⟩
private def two : File String String :=
  {f with
    limit := .full,receipts := [restored,paid],
    heads := [⟨"ущерб",h.ref.occurred,proof,.actual (.established 20 ⟨4,0⟩)⟩,
      ⟨"прибыль",h.ref.occurred,proof,.profit proof trading⟩],
    infringerIncome := some ⟨h.ref.occurred,proof,.established 5 ⟨4,0⟩⟩}
private def legacy : FullDamagesConsistency.History String String :=
  ⟨two,"ущерб","прибыль",20,trading,5,[paid,restored]⟩

theorem complete :
    (FullDamagesConsistency.model String String (String × Nat)).admissible
      ⟨legacy,request.cut,request.known,()⟩ ∧
    FullDamagesFiles.position two request.cut request.known = .ok (⟨20,5,2,0⟩,22) ∧
    balances h two t 12 = .ok ⟨3,12,7⟩ := by
  exact ⟨⟨by decide,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩

private def exactQuery (p d total : Nat) (interest : Nat := 3) : MeasuredSearch.Query where
  request := ⟨request.cut,request.known,⟨fun x => x = p,fun y => y = d,fun _ => True,False,by
    unfold NatInterval; exact ⟨by intros; omega,by intros; omega,by intros; trivial⟩⟩⟩
  limits := ⟨fun i => i = interest,fun v => v = total,by
    unfold NatInterval; exact ⟨by intros; omega,by intros; omega⟩⟩
  gap := false
  gap_exact := by simp
  accept v := decide (v.penalty = p ∧ v.damages = d ∧ v.interest = interest ∧ v.total = total)
  exact := by intro v; simp [SanctionDates.fits]

private theorem accepted_query (file : File String String) (q : MeasuredSearch.Query)
    (test : (MeasuredSearch.review h tariff file t [q]).map List.head? =
      .ok (some (some 12,.confirmed))) :
    LossParagraphs.explains h tariff file t q (some 12) := by
  cases run : MeasuredSearch.review h tariff file t [q] with
  | error err => rw [run] at test; contradiction
  | ok vs =>
    rw [run] at test
    apply (LossParagraphs.review_iff _ _ _ _ _ _ _ run _).mp _ q (.head _)
    cases vs with
    | nil => simp [Except.map] at test
    | cons x xs =>
      have hit : some x = some (some 12,CourtAwardCandidates.Verdict.confirmed) := Except.ok.inj test
      rw [Option.some.inj hit]
      simp

theorem joined :
    LossParagraphs.explains h tariff two t (exactQuery 12 7 22) (some 12) ∧
    LossParagraphs.explains h tariff (reduced 22) t (exactQuery 11 0 14) (some 12) :=
  ⟨accepted_query _ _ rfl,accepted_query _ _ rfl⟩

end LossCases

namespace Actors
open PerformanceActors
open ClaimTransfer.Statutory (Evidence)
open EpisodeSearch (review explains)

private def yes : Evidence := .decided true ⟨1,0⟩
private def no : Evidence := .decided false ⟨1,0⟩
private def act (id who : String) (role : Role) : Conduct String String :=
  {ref := h.ref,id := id,performer := who,when := ⟨1,0⟩,
   service := {contract := h.ref.contract,duty := h.ref.duty,debtor := h.ref.debtor,performer := who,role := role,starts := ⟨0,0⟩,established := yes},
   inPerformance := yes,causedBreach := yes}
private def worker := act "A" "работник" .employee
private def other := act "B" "исполнитель" (.thirdParty .creditorKnewOrShouldKnow)
private def facts : Responsibility.Facts String :=
  {wrongful := yes,inBusiness := no,grade := some (⟨1,0⟩,.ordinaryNegligence)}
private def src : EpisodeSource.Source String String :=
  ⟨⟨h.ref,fun _ => facts,none⟩,worker,[other],f,h,tariff,t⟩
private def changed (v : Responsibility.Facts String) :=
  {src with claim := {src.claim with factsAt := fun _ => v}}
private def q := LossCases.exactQuery 12 1 16
private def full := LossCases.exactQuery 12 5 20

theorem limits :
    (review src [q]).map List.head? = .ok (some (some 12,.confirmed)) ∧
    (review src [full]).map List.head? = .ok (some (some 12,.excluded)) ∧
    (review (changed {facts with grade := some (⟨1,0⟩,.intentional)}) [full]).map List.head? =
      .ok (some (some 12,.confirmed)) := ⟨rfl,rfl,rfl⟩

theorem refusal :
    review (changed {facts with wrongful := no}) [q] = .error .excused ∧
    review (changed {facts with wrongful := .pending}) [q] = .error .unknown ∧
    review {src with rest := [{other with id := worker.id}]} [q] =
      .error (.record (.conflictingEntry "A")) ∧
    review {src with rest := [{other with directRule := some ⟨"law",h.ref,other.performer,yes⟩}]} [q] =
      .error (.record .scope) := ⟨rfl,rfl,rfl,rfl⟩

private def daily := {src with claim := {src.claim with factsAt := fun stamp =>
  if stamp.day = 2 then facts else {facts with wrongful := no}}}
theorem shortened : ((EpisodeSearch.read daily q).map fun row => row.price.awarded) = .ok 1 := rfl

private def sales : PaymentAllocation.Sales String String String :=
  ⟨h.ref.creditor,h.ref.debtor,⟨h.ref.contract,"А",10,1,.penaltyOnly⟩,
    ⟨"второй","Б",7,1,.unsecured⟩,by decide⟩
private def bank : WireEpisode.Payment sales Nat Nat :=
  ⟨⟨⟨sales.opening,{},{}⟩,⟨1,2,0,some 3,some 4⟩,fun _ => 0,.first,1000⟩,
   h.ref.duty,h.currency,"платёж",10,.sarbash⟩
private def internalWire := {bank with history := {bank.history with
  wire := {bank.history.wire with payerBank := 2}}}
private def paidOnThird := LossCases.exactQuery 12 1 15 2

theorem bank_days :
    (WireEpisode.review bank src [paidOnThird]).map List.head? = .ok (some (some 12,.confirmed)) ∧
    (WireEpisode.review bank src [q]).map List.head? = .ok (some (some 12,.excluded)) ∧
    WireEpisode.review internalWire src [q] = .error .bookGap ∧
    (WireEpisode.review {internalWire with reading := .plenum54} src [q]).map List.head? =
      .ok (some (some 12,.confirmed)) ∧
    WireEpisode.review bank {src with archive := {f with receipts := [receipt]}} [q] =
      .error .mismatch := ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem bank_joint : WireEpisode.joint bank src [paidOnThird] (some 12) := by
  have test := bank_days.1
  cases run : WireEpisode.review bank src [paidOnThird] with
  | error err => rw [run] at test; contradiction
  | ok vs =>
    rw [run] at test
    apply (WireEpisode.review_iff _ _ _ _ run _).mp
    cases vs with
    | nil => simp [Except.map] at test
    | cons x xs =>
      have hit : some x = some (some 12,CourtAwardCandidates.Verdict.confirmed) := Except.ok.inj test
      rw [Option.some.inj hit]
      simp

namespace Pair
open PaymentAllocation WireBook WireClaims
private def contracts : Sales String String String :=
  {sales with second := {sales.second with priceRubles := 10}}
private def row (id : String) (i : Side) (n stamp : Nat) : Entry String Nat Nat :=
  ⟨id,i,⟨1,2,0,some stamp,some (stamp+1)⟩,n,10⟩
private def a := row "1" .first 300 3
private def b := row "2" .second 1000 4
private def c := row "3" .first 700 3
private def ledger : Book contracts Nat Nat :=
  ⟨⟨contracts.opening,{},{}⟩,fun _ => 0,.sarbash,h.currency,fun _ => h.ref.duty,[b,a,c]⟩
private def latter : EpisodeSource.Source String String :=
  let ref := {h.ref with contract := contracts.second.id,episode := "второй эпизод"}
  let rename := fun (x : PerformanceActors.Conduct String String) =>
    {x with ref := ref,service := {x.service with contract := ref.contract}}
  {src with
    claim := {src.claim with ref := ref}
    first := rename worker
    rest := [rename other]
    archive := {f with ref := ref}
    hearing := {h with ref := ref}
    tariff := {tariff with ref := ref}
    interest := {t with account := {t.account with ref := ref},agreement := {t.agreement with ref := ref}}}
private def claims : Side → EpisodeSource.Source String String
  | .first => src
  | .second => latter
private def requests : Side → List MeasuredSearch.Query
  | .first => [paidOnThird]
  | .second => [q]

theorem balances :
    (closing ledger 2 .first).principal = 1000 ∧
    (closing ledger 3 .first).principal = 0 ∧
    (closing ledger 3 .second).principal = 1000 ∧
    (closing ledger 4 .second).principal = 0 := ⟨rfl,rfl,rfl,rfl⟩

theorem rejected :
    WireClaims.review {ledger with rows := [a,b,a,c]} claims requests = .error .mismatch ∧
    WireClaims.review {ledger with rows := [a,b,{c with amount := 701}]} claims requests = .error .mismatch ∧
    WireClaims.review {ledger with rows := [{a with wire := internalWire.history.wire},b,c]}
      claims requests = .error .bookGap ∧
    WireClaims.review ledger (fun _ => src) requests = .error .mismatch := ⟨rfl,rfl,rfl,rfl⟩

private def hit : Option Nat × CourtAwardCandidates.Verdict String := (some 12,.confirmed)
private theorem first_hit (xs : Table String) (found : xs.head? = some hit) : hit ∈ xs := by
  cases xs with
  | nil => contradiction
  | cons y ys =>
    have eq : y = hit := Option.some.inj found
    simp [eq]

theorem simultaneous : Joint ledger claims requests (some 12) (some 12) := by
  have test : (WireClaims.review ledger claims requests).map
      (fun pair => (pair.1.head?,pair.2.head?)) = .ok (some hit,some hit) := rfl
  cases run : WireClaims.review ledger claims requests with
  | error err => rw [run] at test; contradiction
  | ok pair =>
    obtain ⟨l,r⟩ := pair
    rw [run] at test
    have eq : (l.head?,r.head?) = (some hit,some hit) := Except.ok.inj test
    exact (WireClaims.review_iff _ _ _ _ _ run _ _).mp
      ⟨first_hit _ (congrArg Prod.fst eq),first_hit _ (congrArg Prod.snd eq)⟩

private def alternative : Side → EpisodeSource.Source String String
  | .first => src
  | .second => {latter with hearing := {latter.hearing with
      assessment := {latter.hearing.assessment with reading := .keepMinimum}}}

private def rateChange (n : Nat) : Side → EpisodeSource.Source String String
  | .first => src
  | .second =>
    let account := latter.interest.account
    let rates := {account.rates with keyRate := fun day => if day = n then (some 7300) else account.rates.keyRate day}
    {latter with interest := {latter.interest with account := {account with rates := rates}}}

theorem shared_inputs :
    WireClaims.review ledger alternative requests = .error .mismatch ∧
    WireClaims.review ledger (rateChange 2) requests = .error .mismatch ∧
    WireClaims.review ledger (rateChange 4) requests = .error .mismatch ∧
    compatible ledger (rateChange 5) := ⟨rfl,rfl,rfl,by decide⟩

private def report (total : Nat) : WireTotals.Report requests where
  query := fun i => match i with
    | .first => paidOnThird
    | .second => q
  requested := by intro i; cases i <;> exact .head _
  cut := rfl
  known := rfl
  total := total

theorem total_found : ∃ m n, WireTotals.JointTotal ledger claims m n [report 31] := by
  apply (WireTotals.search_iff ledger claims [report 31] true (by rfl)).mp
  rfl

theorem conflict : ¬ ∃ m n, WireTotals.JointTotal ledger claims m n [report 31,report 32] :=
  WireTotals.incompatible _ _ (report 31) _ (report 32) rfl rfl (by decide)
    (.head _) (.tail _ (.head _))

theorem only_total (value m n : Nat)
    (ok : WireTotals.JointTotal ledger claims m n [report value]) : value = 31 := by
  obtain ⟨l,h,left,right,total⟩ :=
    WireTotals.total_identity ledger claims (report value) m n _ ok (.head _)
  have first : l.total = 15 := left.2.2.2.2
  have second : h.total = 16 := right.2.2.2.2
  rw [show WireTotals.day (report value) = 4 from rfl,
    show paid ledger 4 .first ledger.rows = 1000 from rfl,
    show paid ledger 4 .second ledger.rows = 1000 from rfl,
    show (ledger.opening.debt .first).total = 1000 from rfl,
    show (ledger.opening.debt .second).total = 1000 from rfl,first,second] at total
  have exactSum : value + 1000 + 1000 = 31 + 1000 + 1000 := total
  exact Nat.add_right_cancel (Nat.add_right_cancel exactSum)

end Pair
end Actors
end Obligations.Audit.ResidualInterestTests
