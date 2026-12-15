import Audit.CreditMoneyVerdict

namespace Obligations.Audit.CreditMoneyAllKeys
open CreditMoneyCatalog CreditMoneyComplete CreditMoneyVersions CreditMoneyTransitions
open CreditMoneyVerdict CreditMoneyLinked CreditMoneyReplay
open BatchCounterSeries BatchCounterBands BatchCounterAsOf
open BatchCounterTotals (through)
open BatchSetoffSeries (File Case)
open Discharge
open CreditMoneyRegistry (Reading)
variable {P Q R : Type} [DecidableEq P]

def onceOnly : List (Key P) → Prop
  | [] => True
  | k::ks => k ∉ ks ∧ onceOnly ks

theorem noDuplicates (xs : List (Slice P)) :
    onceOnly ((ids (keys xs)).map Subtype.val) := by
  rw [values,keys]
  generalize List.bind xs _ = ks
  induction ks with
  | nil => trivial
  | cons k ks ih =>
    rw [distinct]
    split
    · exact ih
    rename_i h
    exact ⟨fun m => h ((kept ..).mp m),ih⟩

variable (f : File P Q R) (dir : Directory P) (a : Case P)
  (hs : List (Instruction P)) (vs : List (Posting P)) (b : Book String P)

def source (z : Slice P) :=
  z.time = ⟨z.time.day,0⟩ ∧ z.posts = through z.time.day vs ∧
  (z.book = b ∨ snapshot f dir hs z.time.day = some z.book)

def common (s : Reading) (x : Slice P) (ys : List (Slice P)) :=
  let ks := keys (x::ys)
  ∃ (u : Version (key ks)) (us : List (Version (key ks)))
    (v : List (CreditMoneySeries.Report (Index ks))),
    raw u = x ∧ us.map raw = ys ∧ joint s u (due u.frame) us v ∧
    (∀ z ∈ u::us, CreditMoneyEvidence.supported f dir a hs vs z) ∧
    reconciled f u us ∧ (∀ i n, uses i n u us ≤ 1) ∧
    (∀ z ∈ u::us, ∀ r : CreditMoneyHistory.Row z.book z.frame.time z.frame.posts,
      ∃ i ∈ ids ks, z.frame.rows i = r)

theorem exact (all : linked f dir a hs vs b) (s : Reading) (x : Slice P)
    (ys : List (Slice P)) (fromBook : ∀ z ∈ x::ys, source f dir hs vs b z) :
    validate s x ys = none ↔ common f dir a hs vs s x ys := by
  rw [CreditMoneyVerdict.exact]
  constructor
  · rintro ⟨u,us,v,eq,rest,w⟩
    have read : (u::us).map raw = x::ys := by rw [List.map_cons,eq,rest]
    have occurs (z) (m : z ∈ u::us) : raw z ∈ x::ys := by
      exact (congrArg (fun l => raw z ∈ l) read).mp (List.mem_map_of_mem _ m)
    have clock := dateNeeded _ _ _ _ ((CreditMoneyTransitions.exact ..).mp w).1
    obtain ⟨cert,account,_,bound,_⟩ := all _ _ u us
      (fun z m => fromBook (raw z) (occurs z m)) clock
    refine ⟨u,us,v,eq,rest,w,cert,account,bound,?_⟩
    intro z m r
    have mem := (covered (x::ys) r.key).mpr ⟨raw z,occurs z m,found (raw z) r⟩
    let i : Index (keys (x::ys)) := ⟨r.key,mem⟩
    exact ⟨i,CreditMoneyCatalog.all _ _,CreditMoneyHistory.sameKey _ _ _ _ _ (z.frame.same i)⟩
  rintro ⟨u,us,v,eq,rest,w,_⟩
  exact ⟨u,us,v,eq,rest,w⟩

end Obligations.Audit.CreditMoneyAllKeys
