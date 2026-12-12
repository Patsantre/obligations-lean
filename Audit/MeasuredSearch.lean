import Audit.MeasuredDates
import Audit.ResidualSearch

namespace Obligations.Audit.MeasuredSearch
open Damages CourtOffsetConsistency CourtInterestSettlement ResidualInterest MeasuredSanctions
open SanctionJournal
open Repeated.AwardsLedger (Snapshot view)
open ResidualSearch (options options_iff)
open CourtAwardCandidates (Verdict combine)

structure Query where
  request : AwardArchive.Request
  limits : SanctionDates.Limits
  gap : Bool
  gap_exact : gap = true ↔ request.observed.gapAllowed
  accept : AmountsDue → Bool
  exact : ∀ v, accept v = true ↔ SanctionDates.fits request.observed limits v

structure Row (K P : Type) where
  query : Query
  snap : Snapshot K P
  journal : List (Receipt K P)
  price : DefaultInterest.Priced

variable {K P : Type} [DecidableEq K] [DecidableEq P]
variable (h : Hearing K P) (terms : TariffFile K P) (f : File K P) (t : Terms K P)

def read (q : Query) : Except (DefaultInterest.Issue K) (Row K P) := do
  let (s,rs) ← (ResidualArchive.load h terms f q.request).mapError DefaultInterest.Issue.damages
  if t.agreement.ref != s.ledger.file.ref then throw .scope
  if t.agreement.mode != .together || t.agreement.applies.atTime s.known != some true then throw .penaltyTerms
  let price ← t.account.price s.ledger.file t.pricing s.cut s.known
  return ⟨q,s,rs,price⟩

def checked (row : Row K P) :=
  ResidualArchive.load h terms f row.query.request = .ok (row.snap,row.journal) ∧
  Priced (view h row.snap) row.snap.ledger.file t row.price

theorem read_ok (q : Query) (row : Row K P) (ok : read h terms f t q = .ok row) :
    row.query = q ∧ checked h terms f t row := by
  cases a : ResidualArchive.load h terms f q.request with
  | error err => simp [read,a,Except.mapError,bind,Except.bind] at ok
  | ok pair =>
    obtain ⟨s,rs⟩ := pair
    simp only [read,a,Except.mapError,bind,Except.bind,pure,Except.pure,throw,MonadExceptOf.throw] at ok
    split at ok
    · contradiction
    rename_i scope
    split at ok
    · contradiction
    rename_i mode
    split at ok
    · contradiction
    rename_i price eq
    cases ok
    simp at scope mode
    exact ⟨rfl,a,scope,mode.1,mode.2,eq⟩

def inside (span : CourtAwardRange.Awards) : Option Nat → Bool
  | none => decide (span = .openMinimum)
  | some n => CourtAwardCandidates.inside span n

theorem inside_iff (span : CourtAwardRange.Awards) (x : Option Nat) :
    inside span x = true ↔ span.admits x := by
  cases x with
  | none => cases span <;> simp [inside,CourtAwardRange.Awards.admits]
  | some n => exact CourtAwardCandidates.inside_exact span n

def assess (row : Row K P) (x : Option Nat) : Verdict K :=
  let s := row.snap
  if inside s.range x then
    match x with
    | none => if row.query.gap then .confirmed else .excluded
    | some n =>
      match ResidualAward.measure s.ledger.file s.cut s.known (uncovered s row.price n) with
      | .error e => .pending e
      | .ok z => if row.query.accept (journal (due row.price n z) row.journal) then .confirmed else .excluded
  else .excluded

theorem assess_iff (row : Row K P) (ok : checked h terms f t row) (x : Option Nat) :
    assess row x = .confirmed ↔
      Verified h terms f row.query.request row.snap row.journal t row.price row.query.limits x := by
  rw [exact_result _ _ _ _ _ _ _ _ _ (ResidualArchive.loaded _ _ _ _ _ _ ok.1) ok.2]
  by_cases inside : inside row.snap.range x = true
  · have mem := (inside_iff ..).mp inside
    cases x with
    | none => simp [assess,inside,allowed,mem,row.query.gap_exact]
    | some n =>
      cases e : ResidualAward.measure row.snap.ledger.file row.snap.cut row.snap.known
          (uncovered row.snap row.price n) with
      | error err => simp [assess,inside,allowed,mem,e]
      | ok z => simp [assess,inside,allowed,mem,e,row.query.exact]
  · have mem := mt (inside_iff row.snap.range x).mpr inside
    simp [assess,inside,allowed,mem]

def unresolved (row : Row K P) (x : Option Nat) (e : Issue K) :=
  row.snap.range.admits x ∧ ∃ n, x = some n ∧
    ResidualAward.measure row.snap.ledger.file row.snap.cut row.snap.known
      (uncovered row.snap row.price n) = .error e

theorem pending_iff (row : Row K P) (x : Option Nat) (e : Issue K) :
    assess row x = .pending e ↔ unresolved row x e := by
  simp only [assess,unresolved]
  split
  · rename_i mem
    have insideRange := (inside_iff ..).mp mem
    cases x with
    | none => simp [insideRange]; split <;> simp
    | some n =>
      cases read : ResidualAward.measure row.snap.ledger.file row.snap.cut row.snap.known
          (uncovered row.snap row.price n) with
      | error err => simp [insideRange,read]
      | ok z => simp [insideRange,read]; split <;> simp
  · rename_i mem
    simp [mt (inside_iff row.snap.range x).mpr mem]

def prepare : List Query → Except (DefaultInterest.Issue K) (List (Row K P))
  | [] => .ok []
  | q :: qs => do
    let row ← read h terms f t q
    return row :: (← prepare qs)

theorem prepare_ok (qs : List Query) (rows : List (Row K P))
    (ok : prepare h terms f t qs = .ok rows) :
    rows.map Row.query = qs ∧ ∀ row ∈ rows, read h terms f t row.query = .ok row := by
  induction qs generalizing rows with
  | nil => cases ok; exact ⟨rfl,by simp⟩
  | cons q qs ih =>
    cases a : read h terms f t q with
    | error err => simp [prepare,a,bind,Except.bind] at ok
    | ok row =>
      cases b : prepare h terms f t qs with
      | error err => simp [prepare,a,b,bind,Except.bind] at ok
      | ok rest =>
        obtain ⟨keys,all⟩ := ih _ b
        simp [prepare,a,b,bind,Except.bind,pure,Except.pure] at ok
        subst rows
        have key := (read_ok _ _ _ _ _ _ a).1
        exact ⟨by simp [keys,key],List.forall_mem_cons.mpr ⟨by rw [key,a],all⟩⟩

def verdict (x : Option Nat) : List (Row K P) → Verdict K
  | [] => .confirmed
  | r :: rs => combine (assess r x) (verdict x rs)

theorem confirmed (x : Option Nat) (rs : List (Row K P)) :
    verdict x rs = .confirmed ↔ ∀ r ∈ rs, assess r x = .confirmed := by
  induction rs with
  | nil => simp [verdict]
  | cons r rs ih =>
    rw [List.forall_mem_cons,← ih]
    cases a : assess r x <;> cases b : verdict x rs <;> simp [verdict,a,b,combine]

theorem excluded (x : Option Nat) (rs : List (Row K P)) :
    verdict x rs = .excluded ↔ ∃ r ∈ rs, assess r x = .excluded := by
  induction rs with
  | nil => simp [verdict]
  | cons r rs ih =>
    simp only [verdict,List.mem_cons,or_imp,exists_or,or_and_right,exists_eq_left,← ih]
    cases assess r x <;> cases verdict x rs <;> simp [combine]

theorem pending (x : Option Nat) (rs : List (Row K P)) (e : Issue K)
    (w : verdict x rs = .pending e) :
    (∃ r ∈ rs, unresolved r x e) ∧ ¬ ∃ r ∈ rs, assess r x = .excluded := by
  refine ⟨?_,fun bad => by have eq := (excluded x rs).mpr bad; rw [w] at eq; contradiction⟩
  induction rs with
  | nil => contradiction
  | cons r rs ih =>
    cases a : assess r x with
    | confirmed =>
      have next : verdict x rs = .pending e := by
        cases b : verdict x rs <;> simp [verdict,a,b,combine] at w ⊢
        exact w
      obtain ⟨q,m,u⟩ := ih next
      exact ⟨_,.tail _ m,u⟩
    | excluded => simp [verdict,a,combine] at w
    | pending err =>
      have eq : err = e := by
        cases b : verdict x rs <;> simp [verdict,a,b,combine] at w <;> exact w
      exact ⟨_,.head _,(pending_iff ..).mp (eq ▸ a)⟩

def review (qs : List Query) : Except (DefaultInterest.Issue K) (List (Option Nat × Verdict K)) := do
  let rows ← prepare h terms f t qs
  return (options (AwardArchive.base h)).map fun x => (x,verdict x rows)

def explains (q : Query) (x : Option Nat) :=
  ∃ s rs price, ResidualArchive.load h terms f q.request = .ok (s,rs) ∧
    Priced (view h s) s.ledger.file t price ∧
    Verified h terms f q.request s rs t price q.limits x

theorem certificate (qs : List Query) (out) (ok : review h terms f t qs = .ok out)
    (x : Option Nat) (v : Verdict K) :
    (x,v) ∈ out ↔ (AwardArchive.base h).admits x ∧
      ∃ rs, prepare h terms f t qs = .ok rs ∧ verdict x rs = v := by
  cases e : prepare h terms f t qs with
  | error err => simp [review,e,bind,Except.bind] at ok
  | ok rs =>
    simp [review,e,bind,Except.bind,pure,Except.pure] at ok
    subst out
    simp [e,options_iff]
    exact ⟨fun ⟨_,m,rfl,w⟩ => ⟨m,w⟩,fun ⟨m,w⟩ => ⟨x,m,rfl,w⟩⟩

theorem review_iff (qs : List Query) (out) (ok : review h terms f t qs = .ok out) (x : Option Nat) :
    (x,Verdict.confirmed) ∈ out ↔ (AwardArchive.base h).admits x ∧
      ∀ q ∈ qs, explains h terms f t q x := by
  rw [certificate _ _ _ _ _ _ ok]
  constructor
  · rintro ⟨mem,rs,checkedRows,w⟩
    obtain ⟨keys,all⟩ := prepare_ok _ _ _ _ _ _ checkedRows
    refine ⟨mem,?_⟩
    intro q m
    rw [← keys] at m
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp m
    have good := (read_ok _ _ _ _ _ _ (all r hr)).2
    exact ⟨_,_,_,good.1,good.2,(assess_iff _ _ _ _ _ good x).mp ((confirmed ..).mp w r hr)⟩
  · rintro ⟨mem,each⟩
    cases e : prepare h terms f t qs with
    | error err => simp [review,e,bind,Except.bind] at ok
    | ok rs =>
      obtain ⟨keys,all⟩ := prepare_ok _ _ _ _ _ _ e
      refine ⟨mem,rs,rfl,(confirmed ..).mpr ?_⟩
      intro r m
      have key : r.query ∈ qs := keys ▸ List.mem_map.mpr ⟨_,m,rfl⟩
      obtain ⟨s,xs,price,load,rated,w⟩ := each _ key
      have good := (read_ok _ _ _ _ _ _ (all r m)).2
      apply (assess_iff _ _ _ _ _ good _).mpr
      rw [good.1] at load
      cases load
      have same := Except.ok.inj (rated.2.2.2.symm.trans good.2.2.2.2)
      subst price
      exact w

theorem nonempty_iff (q : Query) (qs : List Query) (out)
    (ok : review h terms f t (q :: qs) = .ok out) (x : Option Nat) :
    (x,Verdict.confirmed) ∈ out ↔ ∀ u ∈ q :: qs, explains h terms f t u x := by
  rw [review_iff _ _ _ _ _ _ ok]
  refine ⟨And.right,fun all => ⟨?_,all⟩⟩
  obtain ⟨s,rs,price,load,rated,w⟩ := all q (.head _)
  have link := ResidualArchive.loaded _ _ _ _ _ _ load
  have inside := ((exact_result _ _ _ _ _ _ _ _ _ link rated x).mp w).1
  have valid := ((CourtAwardEvidence.facts_exact ..).mp link.facts).2
  exact ((AwardArchive.range_of_file h terms f q.request s link.history valid link.rangeOk x).mp inside).1

theorem no_solution (q : Query) (qs : List Query)
    (excludedAll : (review h terms f t (q :: qs)).map
      (fun vs => vs.all (fun v => v.2 == .excluded)) = .ok true) :
    ¬ ∃ x, ∀ u ∈ q :: qs, explains h terms f t u x := by
  rintro ⟨x,all⟩
  cases run : review h terms f t (q :: qs) with
  | error err => rw [run] at excludedAll; contradiction
  | ok out =>
    rw [run] at excludedAll
    have checks : out.all (fun v => v.2 == .excluded) = true := Except.ok.inj excludedAll
    have hit := (nonempty_iff _ _ _ _ _ _ _ run x).mpr all
    have bad := List.all_eq_true.mp checks _ hit
    contradiction

end Obligations.Audit.MeasuredSearch
