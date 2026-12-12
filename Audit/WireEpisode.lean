import Audit.EpisodeSearch
import Audit.WireTransferParagraphs

namespace Obligations.Audit.WireEpisode
open Consistency WireConsistency PaymentAllocation WireTransferParagraphs
open EpisodeSource (Source)
open MeasuredSearch (Row Query)

/-- Реконструкция для цены по одному из двух договоров. В выписке один
перевод с назначением. Квитанции по санкциям имеют отдельные номера. -/
structure Payment (s : Sales K P I) (B L : Type) where
  history : History s B L
  duty : K
  ruble : K
  id : K
  fee : Nat
  reading : Reading

variable {K P I B L : Type} {s : Sales K P I} [DecidableEq K] [DecidableEq P] [DecidableEq B]
  (p : Payment s B L) (d : Source K P)

def aligned :=
  let h := p.history
  let c := s.contract h.side
  let r := d.claim.ref
  c.id = r.contract ∧ p.duty = r.duty ∧ r.debtor = s.buyer ∧ r.creditor = s.seller ∧
  c.dueDay + 1 = r.occurred.day ∧ d.archive.market.currency = p.ruble ∧
  d.hearing.currency = p.ruble ∧ d.interest.account.currency = p.ruble ∧
  (h.opening.debt h.side).delayInterest = 0 ∧ h.amount ≤ (h.opening.debt h.side).total ∧
  d.archive.receipts.any (fun x => x.id == p.id) = false

instance : Decidable (aligned p d) := by unfold aligned; dsimp only; infer_instance

def base (day : Option Nat) (n : Nat) :=
  let amount := (balances p.history (n-1) day).1.principal
  if (s.contract p.history.side).dueDay < n ∧ 0 < amount then some amount else none

def source (day : Option Nat) : Source K P :=
  {d with
    tariff := {d.tariff with incident := {d.tariff.incident with breachOn := base p day}}
    interest := {d.interest with account := {d.interest.account with
      incident := {d.interest.account.incident with breachOn := base p day}}}}

inductive Error (K : Type) where
  | mismatch
  | bookGap
  | episode (why : EpisodeSearch.Problem K)

def review (qs : List Query) : Except (Error K) (List (Option Nat × CourtAwardCandidates.Verdict K)) :=
  if aligned p d then
    match legalDay p.history.wire p.reading with
    | none => .error .bookGap
    | some day => (EpisodeSearch.review (source p d day) qs).mapError Error.episode
  else .error .mismatch

def assessment (cut : Nat) : Assessment (History s B L) Reading :=
  ⟨p.history,⟨cut,0⟩,⟨cut,0⟩,p.reading⟩

def reports (day : Option Nat) (cut : Nat) (o : Outcome L) :=
  let a := assessment p cut
  Composition.Witness bank a o ∧ o.day = some day ∧
  o.debts = some (balances p.history cut day) ∧
  ∀ stamp, day = some stamp → stamp ≤ cut →
    let pay := paymentCase a p.fee stamp
    let entry := DesignatedTransferParagraphs.statement pay.history
    posting a p.fee = .posted stamp entry ∧
    Composition.Witness DesignatedTransferParagraphs.model pay entry ∧
    o.debts = some (entry.transfer.result.remaining,
      p.history.opening.debt (DesignatedPayment.other p.history.side))

theorem reports_exact (day : Option Nat) (cut : Nat) :
    (∃ o, reports p day cut o) ↔ legalDay p.history.wire p.reading = some day := by
  constructor
  · rintro ⟨o,w,date,_⟩
    exact w.1.2.1.symm.trans date
  · intro eq
    let a := assessment p cut
    have clock : a.knownThrough.before a.cut = false := by simp [a,assessment,Surety.Moment.before]
    refine ⟨bankResult a,(bank_result_exact a clock _).mpr rfl,eq,?_,?_⟩
    · simp [bankResult,a,assessment,eq]
    · intro stamp date vis
      exact (posted_joint a p.fee stamp clock (eq.trans (congrArg some date)) vis).2.imp_right (And.imp_right And.left)

theorem no_reuse (ok : aligned p d) (r : AwardArchive.Request) (f : Damages.File K P)
    (st) (valid : EpisodeSource.Qualified (source p d day) r f st)
    (x) (mem : x ∈ f.receipts) : x.id ≠ p.id := by
  rw [(EpisodeSource.file_identity _ _ _ _ valid).2.2.1] at mem
  have unused := ok.2.2.2.2.2.2.2.2.2.2
  intro eq
  have used : d.archive.receipts.any (fun z => z.id == p.id) = true :=
    List.any_eq_true.mpr ⟨x,mem,by simp [eq]⟩
  rw [unused] at used
  contradiction

def observed (book : Nat → Outcome L) (n : Nat) : Option Nat := do
  let (debt,_) ← (book (n-1)).debts
  if (s.contract p.history.side).dueDay < n ∧ 0 < debt.principal then some debt.principal else none

def linked (day : Option Nat) (book : Nat → Outcome L) :=
  (∀ cut, reports p day cut (book cut)) ∧
  ∀ r, (EpisodeSource.tariff (source p d day) r).incident.breachOn = observed p book ∧
    (EpisodeSource.interest (source p d day) r).account.incident.breachOn = observed p book

theorem linked_iff (day : Option Nat) :
    (∃ book, linked p d day book) ↔ legalDay p.history.wire p.reading = some day := by
  constructor
  · rintro ⟨book,w,_⟩
    exact (reports_exact p day 0).mp ⟨_,w 0⟩
  · intro eq
    obtain ⟨book,w⟩ := Classical.axiomOfChoice (fun cut => (reports_exact p day cut).mpr eq)
    have same : base p day = observed p book := by
      funext n
      simp only [observed,(w (n-1)).2.2.1]
      rfl
    exact ⟨book,w,fun _ => ⟨same,same⟩⟩

def joint (qs : List Query) (x : Option Nat) :=
  aligned p d ∧ (AwardArchive.base d.hearing).admits x ∧
  ∃ day book, linked p d day book ∧ ∀ q ∈ qs, EpisodeSearch.explains (source p d day) q x

theorem review_iff (qs : List Query) (out) (ok : review p d qs = .ok out) (x : Option Nat) :
    (x,CourtAwardCandidates.Verdict.confirmed) ∈ out ↔ joint p d qs x := by
  unfold review at ok
  split at ok
  · rename_i valid
    cases eq : legalDay p.history.wire p.reading with
    | none => rw [eq] at ok; contradiction
    | some day =>
      rw [eq] at ok
      cases run : EpisodeSearch.review (source p d day) qs with
      | error err => simp [run,Except.mapError] at ok
      | ok vs =>
        simp [run,Except.mapError] at ok
        subst out
        rw [EpisodeSearch.review_iff _ _ _ run]
        constructor
        · rintro ⟨mem,all⟩
          obtain ⟨book,w⟩ := (linked_iff p d day).mpr eq
          exact ⟨valid,mem,day,book,w,all⟩
        · rintro ⟨_,mem,y,book,w,all⟩
          cases Option.some.inj (eq.symm.trans ((linked_iff ..).mp ⟨book,w⟩))
          exact ⟨mem,all⟩
  · contradiction

theorem gap_iff (qs : List Query) : review p d qs = .error .bookGap ↔
    aligned p d ∧ p.reading = .sarbash ∧ p.history.wire.payerBank = p.history.wire.creditorBank := by
  have gap : review p d qs = .error .bookGap ↔
      aligned p d ∧ legalDay p.history.wire p.reading = none := by
    unfold review
    split
    · rename_i ok
      cases legalDay p.history.wire p.reading with
      | none => simp [ok]
      | some day => cases run : EpisodeSearch.review (source p d day) qs <;> simp [run,Except.mapError,ok]
    · rename_i bad
      simp [bad]
  rw [gap]
  cases p.reading <;> simp [legalDay]

theorem all_dates {J : Type} (day : Option Nat) (rows : J → Row K P) (j₀ : J)
    (ok : aligned p d) (date : legalDay p.history.wire p.reading = some day)
    (accepted : ∀ j, EpisodeSearch.read (source p d day) (rows j).query = .ok (rows j))
    (free : ∀ j, (rows j).query.request.observed = AwardArchive.unrestricted)
    (limits : ∀ j, (rows j).query.limits = SanctionDates.unrestricted)
    (known : ∀ j, MeasuredSanctions.full (rows j).snap ∨ ∃ v, MeasuredSanctions.attached (rows j).snap v) :
    ∃ book x, (∀ j f st, EpisodeSource.Qualified (source p d day) (rows j).query.request f st →
      ∀ receipt ∈ f.receipts, receipt.id ≠ p.id) ∧ linked p d day book ∧ (AwardArchive.base d.hearing).admits x ∧
      ∀ j, EpisodeSearch.explains (source p d day) (rows j).query x := by
  obtain ⟨book,w⟩ := (linked_iff p d day).mpr date
  obtain ⟨x,all⟩ := EpisodeSearch.all_dates _ rows accepted j₀ free limits known
  refine ⟨book,x,fun _ _ _ valid => no_reuse p d ok _ _ _ valid,w,?_,all⟩
  obtain ⟨f,snap,rs,price,valid,load,rated,proof⟩ := all j₀
  have link := ResidualArchive.loaded _ _ _ _ _ _ load
  rw [EpisodeParagraphs.verified_iff _ _ _ _ _ _ _ valid link,
    LossParagraphs.verified_iff _ _ _ _ _ _ _ _ _ link,
    MeasuredSanctions.exact_result _ _ _ _ _ _ _ _ _ link rated] at proof
  have court := ((CourtAwardEvidence.facts_exact ..).mp link.facts).2
  exact ((AwardArchive.range_of_file _ _ _ _ _ link.history court link.rangeOk x).mp proof.1).1

open PaymentComponents

theorem actual (day : Option Nat) (cut : Nat) (o : Outcome L) (w : reports p day cut o) :
    let h := p.history
    ((h.wire.accountsAsOf h.opening (s.contract h.side).id h.amount cut).map
      (fun book => (book.debt h.side,book.debt (DesignatedPayment.other h.side)))) =
      .ok (balances h cut day) := by
  have date := (reports_exact p day cut).mp ⟨o,w⟩
  have recorded : p.history.wire.performanceDay = day := by
    cases reading : p.reading with
    | plenum54 => simpa [legalDay,reading] using date
    | sarbash =>
      by_cases same : p.history.wire.payerBank = p.history.wire.creditorBank <;>
        simp_all [legalDay,BankPayment.Wire.performanceDay]
  dsimp only
  rw [ledger,recorded]

theorem ordinary (stamp n : Nat)
    (order : (p.history.opening.charges p.history.side).priority = statutory) :
    let h := p.history
    let debt := h.opening.debt h.side
    (base p (some stamp) n).getD 0 =
      if (s.contract h.side).dueDay < n then
        debt.principal - (if stamp < n then h.amount - (debt.costs + debt.useInterest) else 0)
      else 0 := by
  dsimp only
  by_cases late : (s.contract p.history.side).dueDay < n
  · have iff : stamp ≤ n-1 ↔ stamp < n := by omega
    simp only [base,balances,order,iff,late,true_and,if_true]
    split <;> simp [statutoryPrincipal] <;> split <;> simp_all [statutoryPrincipal] <;> omega
  · simp [base,late]

theorem full_window (stamp n : Nat)
    (paid : p.history.amount = (p.history.opening.debt p.history.side).total) :
    let h := p.history
    (base p (some stamp) n).getD 0 =
      if (s.contract h.side).dueDay < n ∧ n ≤ stamp then (h.opening.debt h.side).principal else 0 := by
  let h := p.history
  let debt := h.opening.debt h.side
  let order := (h.opening.charges h.side).priority
  have total := settlementConserves debt h.amount order
  rw [(lastInLine ..).2,show h.amount = debt.total from paid,Nat.sub_self,Nat.add_zero] at total
  have zero := Nat.add_right_cancel (total.trans (Nat.zero_add debt.total).symm)
  unfold Debt.total at zero
  have cleared : (debt.settle h.amount order).remaining.principal = 0 := by
    rw [show h.amount = debt.total from paid]
    unfold Debt.total
    omega
  dsimp only
  by_cases late : (s.contract p.history.side).dueDay < n
  · have iff : stamp ≤ n-1 ↔ ¬ n ≤ stamp := by omega
    by_cases early : n ≤ stamp
    · simp [base,late,balances,iff,early]; split <;> simp_all <;> omega
    · change ((debt.settle h.amount order).remaining.principal) = 0 at cleared
      simp [base,late,balances,iff,early,show ((p.history.opening.debt p.history.side).settle
        p.history.amount (p.history.opening.charges p.history.side).priority).remaining.principal = 0 from cleared]
  · simp [base,late]

end Obligations.Audit.WireEpisode
