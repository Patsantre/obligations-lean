import Audit.BookSiteRegisterTrace
namespace Obligations.Audit.BookSiteRegister
open PlaceOfPerformance BookSite
open PerformanceCosts (Role)
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
open PerformanceTerm TimingOfSale
open BookEarlyRegister (Both hearing readAt row atCut resolvesExact)

abbrev Case := BookEarlyRegister.Case × Version
inductive Lane where
  | strict | broad | demand

def period (s : BookTermRegister.Entry) : Lane → Schedule
  | .strict => s.1.1
  | .broad => s.2.1.1
  | .demand => s.2.2.1
def column (r : BookEarlyRegister.Entry) : Lane → Both
  | .strict => r.1
  | .broad => r.2.1
  | .demand => r.2.2

abbrev Verdict := Option (TenderTiming × Option Bool)
def judge (a : Daily) (e : Both) (b : Bool) (site : Nat) : Verdict :=
  e.map fun pair =>
    let r := if b then pair.2 else pair.1
    (r.timing,if site = a.place then some r.review else none)

def observed (v : Version) (u : BookEarlyRegister.Version) (d : Nat) (s : Schedule)
    (b : Bool) (site n : Nat) : Verdict :=
  match s with
  | .determined w =>
    let a := hearing w u b d n
    some ((assess (origin v) v.moves a site).1,reviewAt (origin v) v.moves a site)
  | _ => none

theorem reviewExact (v : Version) (u : BookEarlyRegister.Version) (d : Nat) (s : Schedule)
    (b : Bool) (site n : Nat) :
    observed v u d s b site n = judge ((record v).2 d) (readAt u d s) b site := by
  cases s <;> try rfl
  rename_i w
  have a := ((resolvesExact w u b d _).mpr rfl n).1
  have z := scope (origin v) v.moves (hearing w u b d n) site _ a
  have e : reviewAt (origin v) v.moves (hearing w u b d n) site =
      if site = ((record v).2 d).place then some (row w u b d).review else none := by
    change _ = if site = location (origin v) d v.moves then _ else _
    split
    · exact z.2.1.mpr (by assumption)
    next h =>
      simp [reviewAt,assess,Tender.assess,attempt,hearing,h]
  simp only [observed,z.1,e,atCut,judge,readAt,Option.map]
  cases b <;> rfl

abbrev Review := Nat → Lane → Bool → Nat → Verdict
def result (x : Case) : Review := fun d lane =>
  judge ((record x.2).2 d) (column (BookEarlyRegister.result x.1 d) lane)

def explains (x : Case) (r : Review) :=
  ∀ d l b site n, observed x.2 x.1.2 d (period (BookTermRegister.result x.1.1 d) l)
    b site n = r d l b site

theorem explainsExact (x : Case) (r : Review) : explains x r ↔ r = result x := by
  have e (d l b site n) :
      observed x.2 x.1.2 d (period (BookTermRegister.result x.1.1 d) l) b site n =
        result x d l b site := by
    rw [reviewExact]
    cases l <;> rfl
  constructor
  · intro h
    funext d l b site
    exact (h d l b site 0).symm.trans (e d l b site 0)
  rintro rfl
  exact e

theorem sameResult (x y : Case) (a : record x.2 = record y.2)
    (b : BookEarlyRegister.result x.1 = BookEarlyRegister.result y.1) :
    result x = result y := by
  funext d l
  simp only [result,a,b]

end Obligations.Audit.BookSiteRegister
