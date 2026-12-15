import Audit.BookClaimReplayQueue
namespace Obligations.Audit.BookClaimReplayDates
open BookClaimSetoff (Timing)
open BookOverdue (day)
open BookClaimBook
open BookClaimHistory (Ledger)
open BookClaimHistoryRows (ledger)
open AssignedSetoff (Reading)
open BookClaimPolicyModel (View possible)
open BookClaimBookModel (Input Result)
open BookClaimSetoffJoint (banned unresolved enabled)
open BookClaimConcurrentJoint (outcome)
open Forgiveness (Release Status fullPayment)
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
open BookClaimReleaseTerms BookClaimReleaseRun
open Forgiveness (Document)
open Surety (Moment)
open BookClaimReplay
open BookClaimReplayOne BookClaimReplayQueue

def belongs (ds : List Doc) (x : Dated) := x.2 ∈ ds

theorem insertion (ds : List Doc) (x : Dated) (xs : List Dated)
    (hx : belongs ds x) (rest : ∀ y ∈ xs, belongs ds y) :
    ∀ y ∈ Delay.orderedInsert (fun x y : Dated => x.1.before y.1) x xs, belongs ds y := by
  induction xs with
  | nil => simpa [Delay.orderedInsert] using hx
  | cons z zs ih =>
    rw [Delay.orderedInsert]
    split
    · simp only [List.forall_mem_cons]
      exact ⟨hx,rest _ (by simp),fun y hy => rest y (by simp [hy])⟩
    · simp only [List.forall_mem_cons]
      exact ⟨rest _ (by simp),ih (fun y hy => rest y (by simp [hy]))⟩

theorem sorted (ds : List Doc) (xs : List Dated) (h : ∀ x ∈ xs, belongs ds x) :
    ∀ y ∈ sort xs, belongs ds y := by
  induction xs with
  | nil => simp [sort]
  | cons x xs ih =>
    exact insertion ds x (sort xs) (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

theorem dated (ds : List Doc) (b : Ledger) (cut known : Moment) (xs : List Dated)
    (h : dates ds b cut known = .ok xs) : ∀ x ∈ xs, belongs ds x := by
  unfold dates at h
  induction ds generalizing xs with
  | nil =>
    rw [List.mapM_nil] at h
    have eq : [] = xs := Except.ok.inj h
    simp [← eq]
  | cons d ds ih =>
    rw [List.mapM_cons] at h
    obtain ⟨item,hfirst,h⟩ := peel h
    obtain ⟨tail,htail,h⟩ := peel h
    obtain ⟨t,_,r⟩ := peel hfirst
    have fst : (t,d) = item := Except.ok.inj r
    have all : item :: tail = xs := Except.ok.inj h
    subst xs item
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hy
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih tail htail x hy)

def individual (ds : List Doc) :=
  ∀ d ∈ ds, ∃ a : Release String, d = .single a

theorem catalog (ds : List Doc) (b : Ledger) (cut known : Moment) (xs : List Dated)
    (h : dates ds b cut known = .ok xs) (only : individual ds) :
    ∀ y ∈ sort xs, ∃ a : Release String, y.2 = .single a ∧ Document.single a ∈ ds := by
  intro y hy
  have mem := sorted ds xs (dated ds b cut known xs h) y hy
  obtain ⟨a,eq⟩ := only _ mem
  exact ⟨a,eq,eq ▸ (show y.2 ∈ ds from mem)⟩

end Obligations.Audit.BookClaimReplayDates
