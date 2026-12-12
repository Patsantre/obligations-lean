import Audit.AwardArchive

namespace Obligations.Audit.AwardParagraphs
open Consistency Composition Damages CourtOffsetConsistency Repeated.AwardsLedger AwardCredits
open PaymentAllocation PaymentDischargeConsistency PenaltyConsistency Paragraphs

variable {K P I : Type} [DecidableEq K] [DecidableEq P]

/-- Вход очередной операции определяется квитанциями, уже проведёнными
в этой выписке. Общий исход хранит все промежуточные состояния. -/
structure Line (K P : Type) where
  row : Receipt K P
  prior : List (Receipt K P)
  side : Side

def active (rs : List (Receipt K P)) (l : Line K P) :=
  target l.row.credit = some l.side ∧ ∃ pre, rs = pre ++ l.row :: l.prior

inductive Index (K P : Type) where
  | court | offset | allocate (line : Line K P) | execute (line : Line K P)

def number : Index K P → Paragraph
  | .court => ⟨.security,4⟩
  | .offset => ⟨.liability,2⟩
  | .allocate _ => ⟨.performance,14⟩
  | .execute _ => ⟨.termination,1⟩

abbrev Journal (K P : Type) := List (Receipt K P) → State

def shares (before after : State) : Amounts :=
  ⟨before.due.first-after.due.first,before.due.second-after.due.second⟩

def book (before after : State) : Account → Nat
  | .debt .first => after.due.first
  | .debt .second => after.due.second
  | .unapplied => after.extra-before.extra

theorem assigned (t u : Surety.Moment) (s next : State) (side : Side) (n : Nat)
    (ok : agrees t u s side n next) :
    Witness combined (input t u s side n) (shares s next,book s next) := by
  obtain ⟨⟨a,o⟩,w,x,y,z⟩ := ok
  have one : o (.debt .first) + a.first = s.due.first := w.1.2.2.1 .first
  have two : o (.debt .second) + a.second = s.due.second := w.1.2.2.1 .second
  change next.due.first = o (.debt .first) at x
  change next.due.second = o (.debt .second) at y
  change next.extra = s.extra + o .unapplied at z
  have eq : shares s next = a := by
    cases a
    simp only [shares,Amounts.mk.injEq] at *
    omega
  have used : book s next = o := by
    funext k
    cases k with
    | debt d => cases d <;> assumption
    | unapplied => simp [book,z]; omega
  rw [eq,used]
  exact w

variable (s : Snapshot K P) (rs : List (Receipt K P)) (n : Nat)

def prior (l : Line K P) : PaymentConsistency.History :=
  ⟨(run (AwardArchive.initial s n) l.prior).due,l.row.amount,.firstThen l.side⟩

def parts : Index K P → Family.Part CourtHistory Penalty.MinimumUnitReading (Journal K P)
  | .court => Family.part court Projection.identity (fun _ => some n)
  | .offset => Family.part (OffsetDamagesConsistency.model K P)
      ⟨fun _ => {s.ledger with sanction := n},fun _ => ()⟩
      (fun j => ((j rs).due.first,(j rs).due.second))
  | .allocate l =>
    {Family.part PaymentConsistency.distribution
      ⟨fun _ => forDistribution.facts (prior s n l),fun _ => ()⟩
      (fun j : Journal K P => shares (j l.prior) (j (l.row :: l.prior))) with
      applies := fun _ => active rs l}
  | .execute l =>
    {Family.part PaymentDischargeConsistency.settlement
      ⟨fun _ => prior s n l,fun _ => ()⟩
      (fun j : Journal K P => book (j l.prior) (j (l.row :: l.prior))) with
      applies := fun _ => active rs l}

def apps : ParagraphSources.Applications (Index K P) CourtHistory Penalty.MinimumUnitReading (Journal K P) where
  number := number
  part := parts s rs n
  registered := by
    intro i
    cases i with
    | court => exact (CourtOffsetConsistency.registered (K := K) (P := P)).1
    | offset => exact (CourtOffsetConsistency.registered (K := K) (P := P)).2
    | allocate _ => exact AwardCredits.registered.1
    | execute _ => exact AwardCredits.registered.2

def possible (a : Assessment CourtHistory Penalty.MinimumUnitReading) (j : Journal K P) :=
  j = run (AwardArchive.initial s n) ∧ ∀ l, active rs l →
    reconciled (input a.cut a.knownThrough (j l.prior) l.side l.row.amount)
      (shares (j l.prior) (j (l.row :: l.prior))) (book (j l.prior) (j (l.row :: l.prior)))

def domain (a : Assessment CourtHistory Penalty.MinimumUnitReading) :=
  court.admissible a ∧ (OffsetDamagesConsistency.model K P).admissible
    (CourtOffsetConsistency.settlement a s.ledger n) ∧
  s.ledger.file.entries a.cut a.knownThrough = .ok rs ∧
  (CourtAwardRange.awards a.history.accrued.amount a.history.floor a.reading).admits (some n)

def model := Family.model (apps s rs n).atParagraph (domain s rs n) (possible s rs n)

theorem registered_run (a : Assessment CourtHistory Penalty.MinimumUnitReading)
    (ok : domain s rs n a) :
    Witness (model s rs n) a (run (AwardArchive.initial s n)) := by
  obtain ⟨valid,records,read,range⟩ := ok
  let j : Journal K P := run (AwardArchive.initial s n)
  have line (l : Line K P) (hl : active rs l) :
      Witness combined (input a.cut a.knownThrough (j l.prior) l.side l.row.amount)
        (shares (j l.prior) (j (l.row :: l.prior)),book (j l.prior) (j (l.row :: l.prior))) := by
    apply assigned
    apply (step_exact _ _ valid.1 ..).mpr
    change applyRow (j l.prior) l.row = _
    simp [applyRow,hl.1]
  apply ((apps s rs n).witness_iff _ _ _ _).mpr
  apply (Family.witness_iff ..).mpr
  refine ⟨⟨rfl,fun l hl => (line l hl).1.2.2⟩,?_⟩
  intro i activeNow
  cases i with
  | court => exact (CourtAwardRange.awards_exact a valid _).mp range
  | allocate l => exact ((Composition.witness_iff ..).mp (line l activeNow)).1
  | execute l => exact ((Composition.witness_iff ..).mp (line l activeNow)).2.1
  | offset =>
    let b := CourtOffsetConsistency.settlement a s.ledger n
    obtain ⟨out,w⟩ := OffsetDamagesConsistency.offset_realizable b records
    have same : out = ((j rs).due.first,(j rs).due.second) := by
      have p : s.ledger.penalties = rs.filter (·.credit == .paidPenalty) :=
        ReceiptHistory.selected_from_all _ _ _ (· == .paidPenalty) read records.2.2.2.1
      have d : s.ledger.damages = rs.filter (·.credit == .paidDamages) :=
        ReceiptHistory.selected_from_all _ _ _ (· == .paidDamages) read records.2.2.2.2.1
      have pm : sumCredits s.ledger.penalties .paidPenalty = sumCredits rs .paidPenalty := by
        rw [p]
        exact PerformanceInKind.CourtPayment.sumCredits_filter _ _ _ (by intro r _ eq; simp [eq])
      have dm : sumCredits s.ledger.damages .paidDamages = sumCredits rs .paidDamages := by
        rw [d]
        exact PerformanceInKind.CourtPayment.sumCredits_filter _ _ _ (by intro r _ eq; simp [eq])
      dsimp only [j]
      rw [run_exact,← pm,← dm]
      exact w.1.1
    rw [same] at w
    exact w

theorem jointly_realizable : JointlyRealizable (model s rs n) :=
  fun a valid => ⟨_,registered_run s rs n a valid⟩

theorem archive_run (h : Hearing K P) (terms : TariffFile K P) (f : File K P) (r : AwardArchive.Request)
    (ok : AwardArchive.Linked h terms f r s rs)
    (chosen : s.range.admits (some n)) :
    let a := (view h s).assessment
    (model s rs n).admissible a ∧ Witness (model s rs n) a (run (AwardArchive.initial s n)) := by
  intro a
  have valid : domain s rs n a := by
    refine ⟨ok.ready.2.1,ok.ready.2.2.1,?_,
      ((AwardArchive.range_exact _ _ _ _ _ _ ok _).mp chosen).1⟩
    change s.ledger.file.entries s.cut s.known = .ok rs
    rw [ok.history,ok.cut,ok.known]
    exact ok.read
  exact ⟨valid,registered_run s rs n a valid⟩

def Verified (h : Hearing K P) (terms : TariffFile K P)
    (snap : I → Snapshot K P) (rows : I → List (Receipt K P)) (x : Option Nat) :=
  AwardArchive.Joint h terms snap rows x ∧
  ∀ i, let a := (view h (snap i)).assessment
       match x with
       | none => court.gap a ()
       | some v => (model (snap i) (rows i) v).admissible a ∧
          Witness (model (snap i) (rows i) v) a (run (AwardArchive.initial (snap i) v))

variable (h : Hearing K P) (terms : TariffFile K P) (f : File K P)
  (requests : I → AwardArchive.Request) (snap : I → Snapshot K P) (rows : I → List (Receipt K P))

theorem verified_iff (accepted : ∀ i, AwardArchive.load h terms f (requests i) = .ok (snap i,rows i))
    (x : Option Nat) : Verified h terms snap rows x ↔ ∀ i, allowed (snap i) x := by
  have eq := AwardArchive.exact_at _ _ _ _ _ _ accepted x
  refine ⟨fun v => eq.mp v.1,fun ok => ⟨eq.mpr ok,?_⟩⟩
  intro i
  cases x with
  | none => exact (eq.mpr ok i).2
  | some v => exact archive_run _ _ _ _ _ _ _ (AwardArchive.loaded _ _ _ _ _ _ (accepted i)) (ok i).1

theorem all_dates (accepted : ∀ i, AwardArchive.load h terms f (requests i) = .ok (snap i,rows i))
    (i₀ : I) (free : ∀ i, (requests i).observed = AwardArchive.unrestricted) :
    ∃ x, Verified h terms snap rows x := by
  obtain ⟨x,w⟩ := AwardArchive.joint _ _ _ _ _ _ accepted i₀ free
  exact ⟨x,(verified_iff _ _ _ _ _ _ accepted _).mpr
    ((AwardArchive.exact_at _ _ _ _ _ _ accepted x).mp w)⟩

theorem checked_dates (accepted : ∀ i, AwardArchive.load h terms f (requests i) = .ok (snap i,rows i))
    (i₀ : I) :
    (∃ x, Verified h terms snap rows x) ↔ Repeated.Pairwise (fun i => allowed (snap i)) := by
  rw [← AwardArchive.pairwise_iff _ _ _ _ _ _ accepted i₀]
  exact ⟨fun ⟨x,w⟩ => ⟨x,w.1⟩,fun ⟨x,w⟩ => ⟨x,(verified_iff _ _ _ _ _ _ accepted _).mpr
    ((AwardArchive.exact_at _ _ _ _ _ _ accepted x).mp w)⟩⟩

end Obligations.Audit.AwardParagraphs

namespace Obligations.Audit.AwardParagraphs.Example
open CourtAwardHistory.Examples AwardArchive CourtOffsetConsistency Repeated.AwardsLedger

private def smallTerms : TariffFile String String :=
  {terms with clause := {terms.clause with tariff := PenaltyConsistency.fixed 1},agreed := 1,fixedClause := rfl}

private def minimum (reading : Penalty.MinimumUnitReading) : Hearing String String :=
  let a := hearing.assessment
  {hearing with assessment := {a with reading, history := {a.history with accrued := ⟨.contract,1⟩,floor := 0}}}

private def request : Request := ⟨⟨2,0⟩,⟨2,0⟩,unrestricted⟩
private def data (r : Penalty.MinimumUnitReading) :=
  (load (minimum r) smallTerms beforeDecision.ledger.file request).toOption.get (by cases r <;> rfl)
private def verified (r : Penalty.MinimumUnitReading) (x : Option Nat) :=
  Verified (minimum r) smallTerms (fun _ : Unit => (data r).1) (fun _ => (data r).2) x

private theorem result (r : Penalty.MinimumUnitReading) (x : Option Nat) :
    verified r x ↔ allowed (data r).1 x := by
  have check (_i : Unit) : load (minimum r) smallTerms beforeDecision.ledger.file request =
      .ok ((data r).1,(data r).2) := by cases r <;> rfl
  exact (verified_iff (minimum r) smallTerms beforeDecision.ledger.file (fun _ : Unit => request)
    (fun _ => (data r).1) (fun _ => (data r).2) check x).trans
    ⟨fun all => all (),fun w _ => w⟩

theorem book (x : Option Nat) : verified .bookGap x ↔ x = none := by
  rw [result]
  cases x with
  | none => exact ⟨fun _ => rfl,fun _ => ⟨trivial,trivial⟩⟩
  | some n => exact ⟨fun w => False.elim w.1,fun h => by contradiction⟩

theorem reconstruction (x : Option Nat) : verified .keepMinimum x ↔ x = some 1 := by
  rw [result]
  cases x with
  | none => exact ⟨fun w => False.elim w.1,fun h => by contradiction⟩
  | some n =>
    constructor
    · exact fun w => congrArg some (Nat.le_antisymm w.1.2 w.1.1)
    · intro e
      cases e
      exact ⟨⟨Nat.le_refl _,Nat.le_refl _⟩,trivial,trivial,trivial⟩

end Obligations.Audit.AwardParagraphs.Example
