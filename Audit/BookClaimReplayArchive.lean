import Audit.BookClaimReplayLoop
namespace Obligations.Audit.BookClaimReplayArchive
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
open BookClaimReplayDates
open BookClaimReplayLoop

theorem add (a : Release String) (xs : List Doc) (h : individual xs) :
    individual (.single a :: xs) := by
  intro d hd
  rcases List.mem_cons.mp hd with rfl | m
  · exact ⟨a,rfl⟩
  · exact h _ m

theorem rev (xs : List Doc) (h : individual xs) : individual xs.reverse := by
  induction xs with
  | nil => exact h
  | cons x xs ih =>
    rw [List.reverse_cons]
    intro d hd
    have part (ys : List Doc) (m : d ∈ ys ++ [x]) : d ∈ ys ∨ d = x := by
      induction ys with
      | nil => exact Or.inr (by simpa using m)
      | cons z zs step =>
        rcases List.mem_cons.mp m with rfl | r
        · exact .inl (List.mem_cons_self ..)
        · exact (step r).imp_left (List.mem_cons_of_mem _)
    rcases part _ hd with r | m
    · exact ih (fun y hy => h _ (List.mem_cons_of_mem _ hy)) d r
    · exact h _ (by simp [m])

theorem uniqueDocs (xs : List Doc) (h : individual xs) : individual xs.eraseDups := by
  suffices ∀ ys acc : List Doc, individual ys → individual acc →
      individual (List.eraseDups.loop ys acc) from this xs [] h (by intro d hd; cases hd)
  intro ys acc
  induction ys generalizing acc with
  | nil => exact fun _ good => rev acc good
  | cons d ds ih =>
    intro good old
    have tail : individual ds := fun e he => good e (List.mem_cons_of_mem _ he)
    cases seen : acc.elem d <;> simp only [List.eraseDups.loop,seen]
    · obtain ⟨a,rfl⟩ := good d (List.mem_cons_self ..)
      exact ih _ tail (add _ _ old)
    · exact ih _ tail old

def ready (b : Ledger) (cut : Moment) :=
  b.pacts = [] ∧ b.releases = [] ∧ b.throughDate cut = b

def initial (b : Ledger) (cut : Moment) :=
  (∀ p ∈ b.pacts, p.fromRelease = false) ∧ b.releases = [] ∧ b.throughDate cut = b

theorem noPacts (b : Ledger) (cut : Moment) (init : ready b cut) : initial b cut := by
  refine ⟨?_,init.2⟩
  rw [init.1]
  intro p hp
  cases hp

theorem retain (ps : List Pact) (ds : List Doc)
    (ordinary : ∀ p ∈ ps, p.fromRelease = false) :
    ps.filter (keep ds) = ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have yes : keep ds p = true := by simp [keep,ordinary p (List.mem_cons_self ..)]
    rw [List.filter_cons,if_pos yes,ih (fun q h => ordinary q (List.mem_cons_of_mem _ h))]

theorem recover (doc : Doc) (ds : List Doc) (b : Ledger) (cut known : Moment) (o : Receipt)
    (start : initial b cut) (only : individual ds)
    (success : run doc ds b cut known = .ok o) :
    o.book.releases = ds ∧ base o.book = b := by
  unfold run at success
  obtain ⟨xs,hx,success⟩ := peel success
  obtain ⟨last,hl,success⟩ := peel success
  have init : valid ds b cut b := by
    refine ⟨?_,start.2.2⟩
    unfold strip
    rw [retain _ _ start.1]
  have endState := loop ds b cut known doc (sort xs) ⟨b,none,.noRelease⟩ last init
    (catalog ds b cut known xs hx only) hl
  have eq : Forgiveness.Result.mk last.2.2 last.2.1 {last.1 with releases := ds} = o :=
    Except.ok.inj success
  subst o
  refine ⟨rfl,?_⟩
  change ({strip ds last.1 with releases := []} : Ledger) = b
  rw [endState.1]
  exact congrArg (fun rs => {b with releases := rs}) start.2.1.symm

end Obligations.Audit.BookClaimReplayArchive
