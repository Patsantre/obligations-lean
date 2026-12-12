import Audit.ClaimCalendar
import Audit.WireBook

namespace Obligations.Audit.WireClaims
open WireBook WireConsistency PaymentAllocation DesignatedPayment EpisodeSource
open MeasuredSearch (Query Row)
open CourtAwardCandidates (Verdict)

variable {K P I B L : Type} {s : Sales K P I} [DecidableEq K] [DecidableEq P] [DecidableEq B]
  (b : Book s B L)

def fresh : List K → Bool
  | [] => true
  | id :: ids => !(ids.contains id) && fresh ids

def separate (xs ys : List K) := xs.any (fun id => ys.contains id) = false
instance (xs ys : List K) : Decidable (separate xs ys) := by unfold separate; infer_instance

private theorem absent (x : K) (zs : List K) : zs.contains x = false ↔ x ∉ zs := by
  induction zs with
  | nil => simp
  | cons z zs step =>
    simp [List.contains] at step ⊢
    by_cases e : x = z <;> simp [List.elem,step,e]
    have diff : (x == z) = false := by
      cases t : x == z with
      | false => rfl
      | true => exact False.elim (e (eq_of_beq t))
    simp [diff,step]

theorem fresh_unique (xs : List K) (ok : fresh xs = true) (id : K) :
    (xs.filter (fun x => x == id)).length ≤ 1 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp [fresh,absent] at ok
    by_cases e : (x == id) = true
    · have eq := eq_of_beq e
      have empty : xs.filter (fun y => y == id) = [] := by
        cases h : xs.filter (fun y => y == id) with
        | nil => rfl
        | cons y ys =>
          have m : y ∈ xs.filter (fun t => t == id) := by rw [h]; simp
          obtain ⟨mem,same⟩ := List.mem_filter.mp m
          have yx := (eq_of_beq same).trans eq.symm
          rw [yx] at mem
          exact False.elim (ok.1 mem)
      simp [List.filter,e,empty]
    · simpa [List.filter,e] using ih ok.2

theorem separate_iff (xs ys : List K) :
    separate xs ys ↔ ∀ x ∈ xs, x ∉ ys := by
  induction xs with
  | nil => simp [separate]
  | cons x xs ih =>
    rw [List.forall_mem_cons,← ih]
    simp [separate,absent]

def received (i : Side) : List (Entry K B L) → Nat
  | [] => 0
  | x :: xs =>
    let amount := if x.side = i then
        match legalDay x.wire b.reading with
        | some (some _) => x.amount
        | _ => 0
      else 0
    amount + received i xs

theorem paid_le (i : Side) (cut : Nat) (xs : List (Entry K B L)) :
    paid b cut i xs ≤ received b i xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    apply Nat.add_le_add _ ih
    unfold contribution
    split
    · cases legalDay x.wire b.reading with
      | none => exact Nat.le_refl _
      | some day => cases day <;> simp <;> split <;> omega
    · exact Nat.le_refl _

def ids (d : Source K P) := d.archive.receipts.map Damages.Receipt.id

def aligned (i : Side) (d : Source K P) :=
  let r := d.claim.ref
  (s.contract i).id = r.contract ∧ b.duty i = r.duty ∧ r.debtor = s.buyer ∧ r.creditor = s.seller ∧
  (s.contract i).dueDay + 1 = r.occurred.day ∧ d.archive.market.currency = b.ruble ∧
  d.hearing.currency = b.ruble ∧ d.interest.account.currency = b.ruble ∧
  (b.opening.debt i).delayInterest = 0 ∧ received b i b.rows ≤ (b.opening.debt i).total ∧
  separate (b.rows.map Entry.id) (ids d)

instance (i : Side) (d : Source K P) : Decidable (aligned b i d) := by
  unfold aligned; dsimp only; infer_instance

theorem balance (i : Side) (d : Source K P) (ok : aligned b i d)
    (book : Nat → Accounts s) (w : Ledger b book) (n : Nat) :
    ((book n).debt i).total + paid b n i b.rows = (b.opening.debt i).total := by
  have cap := Nat.le_trans (paid_le b i n b.rows) ok.2.2.2.2.2.2.2.2.2.1
  simpa only [Nat.sub_eq_zero_of_le cap,Nat.add_zero] using conserved b n book w i

def fromDebt {s : Sales K P I} (i : Side) (d : Source K P) (principal : Nat → Nat) : Source K P :=
  let base := fun n => if (s.contract i).dueDay < n ∧ 0 < principal (n-1) then some (principal (n-1)) else none
  {d with
    tariff := {d.tariff with incident := {d.tariff.incident with breachOn := base}}
    interest := {d.interest with account := {d.interest.account with
      incident := {d.interest.account.incident with breachOn := base}}}}

def computed (i : Side) (d : Source K P) :=
  fromDebt (s := s) i d (fun n => (closing b n i).principal)

def observed (book : Nat → Accounts s) (i : Side) (d : Source K P) :=
  fromDebt (s := s) i d (fun n => ((book n).debt i).principal)

theorem same (book : Nat → Accounts s) (w : Ledger b book) (i : Side) (d : Source K P) :
    observed book i d = computed b i d := by
  unfold observed computed
  simp only [exact_balance b _ book w]

def known := b.rows.all fun x => (legalDay x.wire b.reading).isSome

theorem known_iff : known b = true ↔ ∃ book, Ledger b book := by
  rw [ledger_iff]
  simp [known,List.all_eq_true]
  have aux (x : Option (Option Nat)) : x.isSome = true ↔ x ≠ none := by cases x <;> simp
  simp only [aux]

theorem gap_iff : known b = false ↔
    b.reading = .sarbash ∧ ∃ x ∈ b.rows, x.wire.payerBank = x.wire.creditorBank := by
  have neg : known b = false ↔ ¬ known b = true := by cases known b <;> simp
  rw [neg,known_iff,ledger_iff]
  cases b.reading <;> simp [legalDay]

variable (ds : Side → Source K P)

def compatible := fresh (b.rows.map Entry.id) = true ∧
  aligned b .first (ds .first) ∧ aligned b .second (ds .second) ∧
  separate (ids (ds .first)) (ids (ds .second)) ∧
  (ds .first).hearing.assessment.reading = (ds .second).hearing.assessment.reading ∧
  ClaimCalendar.test (ds .first) (ds .second) b.ruble

instance : Decidable (compatible b ds) := by unfold compatible; infer_instance

theorem shared (ok : compatible b ds) :
    ∃ reading, ∃ cal : ClaimCalendar.Calendar K, cal.ruble = b.ruble ∧ ∀ i,
      (ds i).hearing.assessment.reading = reading ∧ ClaimCalendar.Fits (ds i) cal := by
  obtain ⟨cal,rub,l,r⟩ := (ClaimCalendar.test_iff ..).mp ok.2.2.2.2.2
  refine ⟨(ds .first).hearing.assessment.reading,cal,rub,?_⟩
  intro i
  cases i
  · exact ⟨rfl,l⟩
  · exact ⟨ok.2.2.2.2.1.symm,r⟩

theorem distinct (ok : compatible b ds) :
    (ds .first).claim.ref.contract ≠ (ds .second).claim.ref.contract := by
  rw [← ok.2.1.1,← ok.2.2.1.1]
  exact s.distinct

theorem no_reuse (ok : compatible b ds) (i : Side)
    (r : AwardArchive.Request) (f : Damages.File K P) (st)
    (valid : Qualified (computed b i (ds i)) r f st)
    (x) (mem : x ∈ b.rows) (y) (entry : y ∈ f.receipts) : x.id ≠ y.id := by
  have a : aligned b i (ds i) := by cases i; exact ok.2.1; exact ok.2.2.1
  have sep := (separate_iff ..).mp a.2.2.2.2.2.2.2.2.2.2
  rw [(file_identity _ _ _ _ valid).2.2.1] at entry
  intro eq
  exact sep _ (List.mem_map.mpr ⟨x,mem,rfl⟩) (List.mem_map.mpr ⟨y,entry,eq.symm⟩)

theorem separate_files (ok : compatible b ds)
    (l r : AwardArchive.Request) (f g : Damages.File K P) (u v)
    (left : Qualified (computed b .first (ds .first)) l f u)
    (right : Qualified (computed b .second (ds .second)) r g v)
    (x) (hx : x ∈ f.receipts) (y) (hy : y ∈ g.receipts) : x.id ≠ y.id := by
  rw [(file_identity _ _ _ _ left).2.2.1] at hx
  rw [(file_identity _ _ _ _ right).2.2.1] at hy
  intro eq
  exact (separate_iff ..).mp ok.2.2.2.1 x.id (List.mem_map.mpr ⟨x,hx,rfl⟩)
    (List.mem_map.mpr ⟨y,hy,eq.symm⟩)

inductive Error (K : Type) where
  | bookGap
  | mismatch
  | episode (i : Side) (why : EpisodeSearch.Problem K)

abbrev Table (K : Type) := List (Option Nat × Verdict K)

variable (qs : Side → List Query)

def review : Except (Error K) (Table K × Table K) := do
  if !known b then throw .bookGap
  if ¬compatible b ds then throw .mismatch
  let l ← (EpisodeSearch.review (computed b .first (ds .first)) (qs .first)).mapError (Error.episode .first)
  let r ← (EpisodeSearch.review (computed b .second (ds .second)) (qs .second)).mapError (Error.episode .second)
  return (l,r)

def fits (book : Nat → Accounts s) (i : Side) (x : Option Nat) :=
  (AwardArchive.base (ds i).hearing).admits x ∧
  ∀ q ∈ qs i, EpisodeSearch.explains (observed book i (ds i)) q x

def Joint (x y : Option Nat) :=
  compatible b ds ∧ ∃ book, Ledger b book ∧ fits ds qs book .first x ∧ fits ds qs book .second y

theorem joint_calendar (x y : Option Nat) (ok : Joint b ds qs x y) :
    ∃ book reading, ∃ cal : ClaimCalendar.Calendar K, Ledger b book ∧ cal.ruble = b.ruble ∧
      fits ds qs book .first x ∧ fits ds qs book .second y ∧
      ∀ i, (observed book i (ds i)).hearing.assessment.reading = reading ∧
        ClaimCalendar.Fits (observed book i (ds i)) cal ∧
        ∀ r n base ordinary, ClaimCalendar.covers (ds i) n →
          (interest (observed book i (ds i)) r).account.charge n base ordinary =
            (ClaimCalendar.withCalendar (ds i) cal).charge n base ordinary := by
  obtain ⟨valid,book,w,l,h⟩ := ok
  obtain ⟨reading,cal,rub,all⟩ := shared b ds valid
  refine ⟨book,reading,cal,w,rub,l,h,?_⟩
  intro i
  obtain ⟨eq,fit⟩ := all i
  exact ⟨eq,fit,fun _ n base ordinary day =>
    ClaimCalendar.charge (ds i) cal fit n base day ordinary⟩

theorem review_iff (l r : Table K) (ok : review b ds qs = .ok (l,r)) (x y : Option Nat) :
    (x,Verdict.confirmed) ∈ l ∧ (y,Verdict.confirmed) ∈ r ↔ Joint b ds qs x y := by
  simp only [review,bind,Except.bind,throw,MonadExceptOf.throw,pure,Except.pure,Except.mapError] at ok
  split at ok
  · contradiction
  rename_i seen
  split at ok
  · contradiction
  rename_i matchIds
  simp at seen matchIds
  obtain ⟨book,w⟩ := (known_iff b).mp seen
  cases left : EpisodeSearch.review (computed b .first (ds .first)) (qs .first) with
  | error err => rw [left] at ok; contradiction
  | ok first =>
    rw [left] at ok
    cases right : EpisodeSearch.review (computed b .second (ds .second)) (qs .second) with
    | error err => rw [right] at ok; contradiction
    | ok second =>
      rw [right] at ok
      cases ok
      rw [EpisodeSearch.review_iff _ _ _ left,EpisodeSearch.review_iff _ _ _ right]
      constructor
      · intro both
        refine ⟨matchIds,book,w,?_⟩
        simp only [fits,same b book w]
        exact both
      · rintro ⟨_,otherBook,valid,both⟩
        simp only [fits,same b otherBook valid] at both
        exact both

theorem all_dates {J : Side → Type} (rows : ∀ i, J i → Row K P) (first : ∀ i, J i)
    (ok : compatible b ds) (seen : known b = true)
    (accepted : ∀ i j, EpisodeSearch.read (computed b i (ds i)) (rows i j).query = .ok (rows i j))
    (free : ∀ i j, (rows i j).query.request.observed = AwardArchive.unrestricted)
    (limits : ∀ i j, (rows i j).query.limits = SanctionDates.unrestricted)
    (caps : ∀ i j, MeasuredSanctions.full (rows i j).snap ∨ ∃ v, MeasuredSanctions.attached (rows i j).snap v) :
    ∃ book, ∃ choices : Side → Option Nat, Ledger b book ∧
      (∀ i n, ((book n).debt i).total + paid b n i b.rows = (b.opening.debt i).total) ∧
      ∀ i j, EpisodeSearch.explains (observed book i (ds i)) (rows i j).query (choices i) := by
  obtain ⟨book,w⟩ := (known_iff b).mp seen
  have each (i : Side) := EpisodeSearch.all_dates _ (rows i) (accepted i) (first i)
    (free i) (limits i) (caps i)
  obtain ⟨choices,all⟩ := Classical.axiomOfChoice each
  refine ⟨book,choices,w,?_,?_⟩
  · intro i
    have a : aligned b i (ds i) := by cases i; exact ok.2.1; exact ok.2.2.1
    exact balance _ _ _ a _ w
  · intro i j
    rw [same b book w]
    exact all i j

end Obligations.Audit.WireClaims
