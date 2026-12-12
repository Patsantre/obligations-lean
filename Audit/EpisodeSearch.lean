import Audit.EpisodeParagraphs
import Audit.MeasuredSearch

namespace Obligations.Audit.EpisodeSearch
open Damages EpisodeSource MeasuredSearch
open ResidualSearch (options options_iff)
open Repeated.AwardsLedger (view)
open ResidualInterest CourtInterestSettlement
open CourtAwardCandidates (Verdict)

inductive Problem (K : Type) where
  | record (e : Damages.Issue K)
  | excused
  | unknown
  | calculation (e : DefaultInterest.Issue K)

variable {K P : Type} [DecidableEq K] [DecidableEq P] (d : Source K P)

def read (q : Query) : Except (Problem K) (Row K P) := do
  let (f,st) ← (qualify d q.request).mapError Problem.record
  match st with
  | .unknown => throw .unknown
  | .excused => throw .excused
  | .liable =>
    (MeasuredSearch.read d.hearing (tariff d q.request) f
      (interest d q.request) q).mapError Problem.calculation

theorem read_ok (q : Query) (row : Row K P) (ok : read d q = .ok row) :
    row.query = q ∧ ∃ f, Qualified d row.query.request f (liability d row.query.request) ∧
      checked d.hearing (tariff d row.query.request) f (interest d row.query.request) row := by
  cases a : qualify d q.request with
  | error err => simp [read,a,Except.mapError,bind,Except.bind] at ok
  | ok pair =>
    obtain ⟨f,st⟩ := pair
    cases st <;> simp [read,a,Except.mapError,bind,Except.bind,throw,MonadExceptOf.throw] at ok
    cases b : MeasuredSearch.read d.hearing (tariff d q.request) f (interest d q.request) q with
    | error err => rw [b] at ok; contradiction
    | ok u =>
      rw [b] at ok
      cases ok
      obtain ⟨key,good⟩ := MeasuredSearch.read_ok _ _ _ _ _ _ b
      subst q
      have valid := (qualify_iff ..).mp a
      exact ⟨rfl,f,by rw [valid.finding]; exact valid,good⟩

def explains (q : Query) (x : Option Nat) :=
  ∃ f s rs price, Qualified d q.request f (liability d q.request) ∧
    ResidualArchive.load d.hearing (tariff d q.request) f q.request = .ok (s,rs) ∧
    Priced (view d.hearing s) s.ledger.file (interest d q.request) price ∧
    EpisodeParagraphs.Verified d q.request f s rs price q.limits x

theorem assess_iff (row : Row K P) (ok : read d row.query = .ok row) (x : Option Nat) :
    assess row x = .confirmed ↔ explains d row.query x := by
  obtain ⟨_,f,valid,good⟩ := read_ok _ _ _ ok
  have linked := ResidualArchive.loaded _ _ _ _ _ _ good.1
  rw [MeasuredSearch.assess_iff _ _ _ _ _ good x,
    ← LossParagraphs.verified_iff _ _ _ _ _ _ _ _ _ linked,
    ← EpisodeParagraphs.verified_iff _ _ _ _ _ _ _ valid linked]
  constructor
  · exact fun w => ⟨_,_,_,_,valid,good.1,good.2,w⟩
  · rintro ⟨g,s,rs,price,other,load,rated,w⟩
    have same := Except.ok.inj (other.file.symm.trans valid.file)
    subst g
    rw [good.1] at load
    cases load
    have eq := Except.ok.inj (rated.2.2.2.symm.trans good.2.2.2.2)
    subst price
    exact w

def prepare : List Query → Except (Problem K) (List (Row K P))
  | [] => .ok []
  | q :: qs => do
    let row ← read d q
    return row :: (← prepare qs)

theorem prepare_ok (qs : List Query) (rows : List (Row K P))
    (ok : prepare d qs = .ok rows) :
    rows.map Row.query = qs ∧ ∀ row ∈ rows, read d row.query = .ok row := by
  induction qs generalizing rows with
  | nil => cases ok; exact ⟨rfl,by simp⟩
  | cons q qs ih =>
    cases a : read d q with
    | error err => simp [prepare,a,bind,Except.bind] at ok
    | ok row =>
      cases b : prepare d qs with
      | error err => simp [prepare,a,b,bind,Except.bind] at ok
      | ok rest =>
        obtain ⟨keys,all⟩ := ih _ b
        simp [prepare,a,b,bind,Except.bind,pure,Except.pure] at ok
        subst rows
        have key := (read_ok _ _ _ a).1
        exact ⟨by simp [keys,key],List.forall_mem_cons.mpr ⟨by rw [key,a],all⟩⟩

def review (qs : List Query) : Except (Problem K) (List (Option Nat × Verdict K)) := do
  let rows ← prepare d qs
  return (options (AwardArchive.base d.hearing)).map fun x => (x,verdict x rows)

theorem certificate (qs : List Query) (out) (ok : review d qs = .ok out)
    (x : Option Nat) (v : Verdict K) :
    (x,v) ∈ out ↔ (AwardArchive.base d.hearing).admits x ∧
      ∃ rs, prepare d qs = .ok rs ∧ verdict x rs = v := by
  cases e : prepare d qs with
  | error err => simp [review,e,bind,Except.bind] at ok
  | ok rs =>
    simp [review,e,bind,Except.bind,pure,Except.pure] at ok
    subst out
    simp [e,options_iff]
    exact ⟨fun ⟨_,m,rfl,w⟩ => ⟨m,w⟩,fun ⟨m,w⟩ => ⟨x,m,rfl,w⟩⟩

theorem review_iff (qs : List Query) (out) (ok : review d qs = .ok out) (x : Option Nat) :
    (x,Verdict.confirmed) ∈ out ↔ (AwardArchive.base d.hearing).admits x ∧
      ∀ q ∈ qs, explains d q x := by
  rw [certificate _ _ _ ok]
  constructor
  · rintro ⟨mem,rs,checkedRows,w⟩
    obtain ⟨keys,all⟩ := prepare_ok _ _ _ checkedRows
    refine ⟨mem,?_⟩
    intro q m
    rw [← keys] at m
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp m
    exact (assess_iff _ _ (all r hr) x).mp ((confirmed ..).mp w r hr)
  · rintro ⟨mem,each⟩
    cases e : prepare d qs with
    | error err => simp [review,e,bind,Except.bind] at ok
    | ok rs =>
      obtain ⟨keys,all⟩ := prepare_ok _ _ _ e
      refine ⟨mem,rs,rfl,(confirmed ..).mpr ?_⟩
      intro r m
      have key : r.query ∈ qs := keys ▸ List.mem_map.mpr ⟨_,m,rfl⟩
      exact (assess_iff _ _ (all r m) x).mpr (each _ key)

open MeasuredSanctions

variable {I : Type} (rows : I → Row K P)
  (accepted : ∀ i, read d (rows i).query = .ok (rows i))

theorem common (i₀ : I) : ∃ x, ∀ i, (rows i).snap.range.admits x := by
  have one (i) : ∃ x, (rows i).snap.range.admits x := by
    obtain ⟨_,_,_,good⟩ := read_ok _ _ _ (accepted i)
    have ok := ResidualArchive.loaded _ _ _ _ _ _ good.1
    exact AwardArchive.available_nonempty _ _ _ ((CourtAwardEvidence.facts_exact ..).mp ok.facts).2 ok.rangeOk
  have eq (i x) : (rows i).snap.range.admits x ↔ (AwardArchive.base d.hearing).admits x ∧
      ∀ doc, d.archive.penalty = some doc → (rows i).query.request.known.before doc.known = false →
        x = some doc.decision.awarded := by
    obtain ⟨_,f,valid,good⟩ := read_ok _ _ _ (accepted i)
    have ok := ResidualArchive.loaded _ _ _ _ _ _ good.1
    rw [← (file_identity _ _ _ _ valid).2.2.2.2]
    exact AwardArchive.range_of_file _ _ _ _ _ ok.history
      ((CourtAwardEvidence.facts_exact ..).mp ok.facts).2 ok.rangeOk x
  by_cases seen : ∃ i doc, d.archive.penalty = some doc ∧
      (rows i).query.request.known.before doc.known = false
  · obtain ⟨i,doc,record,date⟩ := seen
    obtain ⟨x,mem⟩ := one i
    obtain ⟨base,unique⟩ := (eq i x).mp mem
    refine ⟨x,fun j => (eq j x).mpr ⟨base,?_⟩⟩
    intro other e _
    rw [← Option.some.inj (record.symm.trans e)]
    exact unique _ record date
  · obtain ⟨x,mem⟩ := one i₀
    exact ⟨x,fun j => (eq j x).mpr ⟨((eq i₀ x).mp mem).1,
      fun doc e e' => False.elim (seen ⟨j,doc,e,e'⟩)⟩⟩

theorem all_dates (i₀ : I)
    (free : ∀ i, (rows i).query.request.observed = AwardArchive.unrestricted)
    (limits : ∀ i, (rows i).query.limits = SanctionDates.unrestricted)
    (known : ∀ i, full (rows i).snap ∨ ∃ v, attached (rows i).snap v) :
    ∃ x, ∀ i, explains d (rows i).query x := by
  obtain ⟨x,all⟩ := common d rows accepted i₀
  refine ⟨x,fun i => ?_⟩
  obtain ⟨_,f,valid,good⟩ := read_ok _ _ _ (accepted i)
  have link := ResidualArchive.loaded _ _ _ _ _ _ good.1
  refine ⟨_,_,_,_,valid,good.1,good.2,?_⟩
  rw [EpisodeParagraphs.verified_iff _ _ _ _ _ _ _ valid link,
    LossParagraphs.verified_iff _ _ _ _ _ _ _ _ _ link,
    exact_result _ _ _ _ _ _ _ _ _ link good.2]
  refine ⟨all i,?_⟩
  cases x with
  | none =>
    change (rows i).query.request.observed.gapAllowed
    rw [free]
    trivial
  | some n =>
    let s := (rows i).snap
    let loss := uncovered s (rows i).price n
    have determined : ∃ z, s.ledger.file.boundedDamages loss s.cut s.known = .ok z := by
      rcases known i with mode | ⟨c,found⟩
      · refine ⟨loss,?_⟩
        dsimp only [s]
        simp only [File.boundedDamages,mode.1,mode.2]
        rfl
      · obtain ⟨eq,valid⟩ := (ResidualClause.extract_iff ..).mp found
        have result := LiabilityCapConsistency.amount_result c loss s.cut s.known valid
        rw [eq] at result
        exact ⟨_,result⟩
    obtain ⟨z,result⟩ := determined
    refine ⟨z,ResidualAward.same _ _ _ result,?_⟩
    rw [free,limits]
    exact ⟨trivial,trivial,trivial,trivial,trivial⟩
end Obligations.Audit.EpisodeSearch
