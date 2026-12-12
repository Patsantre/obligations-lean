import Audit.ResidualArchive

namespace Obligations.Audit.ResidualSearch
open Damages CourtOffsetConsistency CourtAwardRange CourtAwardCandidates ResidualArchive ResidualAward
open AwardArchive (Request)
open Repeated.AwardsLedger (Snapshot)

structure Query where
  request : Request
  test : Outcome → Bool
  exact : ∀ o, test o = true ↔ request.observed.holds o

variable {K P : Type} [DecidableEq K] [DecidableEq P]
variable (h : Hearing K P) (terms : TariffFile K P) (f : File K P)

def options (span : Awards) : List (Option Nat) :=
  match span with
  | .openMinimum => [none]
  | .interval l u => (amounts (.interval l u)).map some

theorem options_iff (span : Awards) (x : Option Nat) : x ∈ options span ↔ span.admits x := by
  cases span <;> cases x <;> simp [options,Awards.admits,amounts_exact]

structure Row (K P : Type) where
  query : Query
  snap : Snapshot K P
  journal : List (Receipt K P)

def checked (row : Row K P) :=
  load h terms f row.query.request = .ok (row.snap,row.journal)

def prepare : List Query → Except (Issue K) (List (Row K P))
  | [] => .ok []
  | q :: qs => do
    let (s,xs) ← load h terms f q.request
    return ⟨q,s,xs⟩ :: (← prepare qs)

theorem prepare_ok (qs : List Query) (rows : List (Row K P))
    (ok : prepare h terms f qs = .ok rows) :
    rows.map Row.query = qs ∧ ∀ row ∈ rows, checked h terms f row := by
  induction qs generalizing rows with
  | nil => cases ok; exact ⟨rfl,by simp⟩
  | cons q qs ih =>
    cases a : load h terms f q.request with
    | error err => simp [prepare,a,bind,Except.bind] at ok
    | ok pair =>
      obtain ⟨s,xs⟩ := pair
      cases b : prepare h terms f qs with
      | error err => simp [prepare,a,b,bind,Except.bind] at ok
      | ok rest =>
        obtain ⟨keys,all⟩ := ih _ b
        simp [prepare,a,b,bind,Except.bind,pure,Except.pure] at ok
        subst rows
        exact ⟨by simp [keys],List.forall_mem_cons.mpr ⟨a,all⟩⟩

def assess (row : Row K P) (x : Option Nat) : Verdict K :=
  if x ∈ options row.snap.range then
    match x with
    | none => if row.query.test .openMinimum then .confirmed else .excluded
    | some n =>
      let s := row.snap
      match measure s.ledger.file s.cut s.known (s.ledger.loss.net-n) with
      | .error e => .pending e
      | .ok z => if row.query.test (report row.journal n z) then .confirmed else .excluded
  else .excluded

def matchesRow (row : Row K P) (x : Option Nat) :=
  Verified h terms f row.query.request row.snap row.journal x

theorem assess_iff (row : Row K P) (ok : checked h terms f row) (x : Option Nat) :
    assess row x = .confirmed ↔ matchesRow h terms f row x := by
  have cert := loaded _ _ _ _ _ _ ok
  have test (o) : row.query.test o = true ↔ row.snap.observed.holds o := by
    rw [cert.observed,row.query.exact]
  unfold matchesRow
  rw [verified_iff _ _ _ _ _ _ cert]
  by_cases inside : x ∈ options row.snap.range
  · have mem := (options_iff ..).mp inside
    cases x with
    | none =>
      simpa [assess,inside,allowed,mem,Repeated.AwardsLedger.Observation.holds] using test .openMinimum
    | some n =>
      cases read : measure row.snap.ledger.file row.snap.cut row.snap.known (row.snap.ledger.loss.net-n) with
      | error e => simp [assess,inside,allowed,mem,numeric,read]
      | ok z => simp [assess,inside,allowed,mem,numeric,read,test]
  · have mem := mt (options_iff row.snap.range x).mpr inside
    simp [assess,inside,allowed,mem]

def unresolved (row : Row K P) (x : Option Nat) (e : Issue K) :=
  row.snap.range.admits x ∧ ∃ n, x = some n ∧
    measure row.snap.ledger.file row.snap.cut row.snap.known (row.snap.ledger.loss.net-n) = .error e

theorem pending_iff (row : Row K P) (x : Option Nat) (e : Issue K) :
    assess row x = .pending e ↔ unresolved row x e := by
  simp only [assess,unresolved]
  split
  · rename_i mem
    have inside := (options_iff ..).mp mem
    cases x with
    | none => simp [inside]; split <;> simp
    | some n =>
      cases read : measure row.snap.ledger.file row.snap.cut row.snap.known (row.snap.ledger.loss.net-n) with
      | error err => simp [inside,read]
      | ok z => simp [inside,read]; split <;> simp
  · rename_i mem
    simp [mt (options_iff row.snap.range x).mpr mem]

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

def review (qs : List Query) : Except (Issue K) (List (Option Nat × Verdict K)) := do
  let rows ← prepare h terms f qs
  return (options (AwardArchive.base h)).map fun x => (x,verdict x rows)

def explains (q : Query) (x : Option Nat) :=
  ∃ s rs, load h terms f q.request = .ok (s,rs) ∧ Verified h terms f q.request s rs x

theorem certificate (qs : List Query) (out) (ok : review h terms f qs = .ok out)
    (x : Option Nat) (v : Verdict K) :
    (x,v) ∈ out ↔ (AwardArchive.base h).admits x ∧
      ∃ rs, prepare h terms f qs = .ok rs ∧ verdict x rs = v := by
  cases e : prepare h terms f qs with
  | error err => simp [review,e,bind,Except.bind] at ok
  | ok rs =>
    simp [review,e,bind,Except.bind,pure,Except.pure] at ok
    subst out
    simp [e,options_iff]
    exact ⟨fun ⟨_,m,rfl,w⟩ => ⟨m,w⟩,fun ⟨m,w⟩ => ⟨x,m,rfl,w⟩⟩

theorem review_iff (qs : List Query) (out) (ok : review h terms f qs = .ok out) (x : Option Nat) :
    (x,Verdict.confirmed) ∈ out ↔ (AwardArchive.base h).admits x ∧ ∀ q ∈ qs, explains h terms f q x := by
  rw [certificate _ _ _ _ _ ok]
  constructor
  · rintro ⟨mem,rs,checkedRows,w⟩
    obtain ⟨keys,all⟩ := prepare_ok _ _ _ _ _ checkedRows
    refine ⟨mem,?_⟩
    intro q m
    rw [← keys] at m
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp m
    exact ⟨_,_,all r hr,(assess_iff _ _ _ _ (all r hr) x).mp ((confirmed ..).mp w r hr)⟩
  · rintro ⟨mem,each⟩
    cases e : prepare h terms f qs with
    | error err => simp [review,e,bind,Except.bind] at ok
    | ok rs =>
      obtain ⟨keys,all⟩ := prepare_ok _ _ _ _ _ e
      refine ⟨mem,rs,rfl,(confirmed ..).mpr ?_⟩
      intro r m
      have key : r.query ∈ qs := keys ▸ List.mem_map.mpr ⟨_,m,rfl⟩
      obtain ⟨s,xs,read,w⟩ := each _ key
      have good := all r m
      apply (assess_iff _ _ _ _ good _).mpr
      unfold checked at good
      rw [good] at read
      cases read
      exact w

end Obligations.Audit.ResidualSearch
